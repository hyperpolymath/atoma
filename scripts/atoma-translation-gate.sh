#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/.." && pwd)
export ATOMA=${ATOMA:-$root/tools/atoma/zig-out/bin/atoma}
export COQC=${COQC:-coqc} COQCHK=${COQCHK:-coqchk}
replay="$root/scripts/atoma-replay.sh"
validate="$root/scripts/atoma-translation-validate.sh"
pilot="$root/examples/atoma/source-u8"
mkdir -p "$root/build/atoma-evidence"
work=$(mktemp -d "$root/build/atoma-evidence/translation.XXXXXX")
echo "Translation evidence directory: $work"

check_translation() {
    local source=$1 case_dir="$work/$2"
    mkdir "$case_dir"
    "$ATOMA" source-coq "$source" > "$case_dir/generated.v"
    bash "$replay" "$source" "$case_dir/generated.v" "$case_dir/replay"
    bash "$validate" "$case_dir/replay/source.zig" "$case_dir/replay/AtomaProof.vo" "$case_dir/translation"
    (cd "$case_dir/replay" && sha256sum -c inputs.sha256)
    (cd "$case_dir/translation" && sha256sum -c inputs.sha256)
}

check_translation "$pilot/advance-five.zig" advance-five
cat > "$work/nudge.zig" <<'ZIG'
/// @ensures result == sample +% 7
export fn nudge_byte(sample: u8) callconv(.c) u8 {
    return (7) +% (sample +% 247) +% 9;
}
ZIG
check_translation "$work/nudge.zig" nudge
cp "$work/nudge.zig" "$work/comment-change.zig"
printf '%s\n' '// Equivalent source with different bytes.' >> "$work/comment-change.zig"
check_translation "$work/comment-change.zig" comment-change
grep '  source\.zig$' "$work/nudge/translation/inputs.sha256" > "$work/comment-change/old-source.sha256"
(
    cd "$work/comment-change/translation"
    if sha256sum -c ../old-source.sha256 > ../old-source-check.txt 2>&1; then
        echo 'FAIL old source digest accepted changed bytes' >&2
        exit 1
    fi
    grep -qFx 'source.zig: FAILED' ../old-source-check.txt
)

# Model a common-mode emitter defect in both legacy generation and legacy
# audit. ECHIDNA, coqc and coqchk remain the genuine tools.
cat > "$work/paired-emitter" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 && -f $2 ]] || exit 2
case $1 in
    source-coq) cat "$CONTROL_MODEL" ;;
    source-coq-audit) cat "$CONTROL_AUDIT" ;;
    *) exit 2 ;;
esac
SH
chmod +x "$work/paired-emitter"

expect_refusal() {
    local case_dir=$1 source=$2 model=$3 verdict=$4
    local translation="$case_dir/translation"
    if bash "$validate" "$source" "$model" "$translation" > "$case_dir/refusal.log" 2>&1; then
        echo "FAIL translation accepted $case_dir" >&2
        exit 1
    fi
    grep -qFx 'TRANSLATION-REFUSED: source and compiled model did not validate' "$case_dir/refusal.log" \
        || { cat "$case_dir/refusal.log" >&2; return 1; }
    [[ ! -e $translation/receipt.json && ! -e $translation/U8Translation.vo ]]
    (
        cd "$translation"
        cmp -- "$source" source.zig
        cmp -- "$model" AtomaProof.vo
        sha256sum -c submitted.sha256
        sha256sum -c dependencies.sha256
        cat > Refusal.v <<COQ
Require AtomaProof SourceBytes U8Source.
Theorem refusal_reason :
  U8Source.check SourceBytes.bytes AtomaProof.body AtomaProof.specification = $verdict.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions refusal_reason.
Print Assumptions AtomaProof.atoma_u8.
COQ
        timeout -k 5 120 "$COQC" -q -Q . '' Refusal.v > refusal-assumptions.txt 2> refusal-assumptions.stderr \
            || { cat refusal-assumptions.stderr >&2; exit 1; }
        [[ $(grep -c '^Closed under the global context$' refusal-assumptions.txt) == 2 ]]
        ! grep -q '^Axioms:' refusal-assumptions.txt
        timeout -k 5 120 "$COQCHK" -silent -Q . '' ScalarSource U8Source SourceBytes AtomaProof Refusal \
            > refusal-coqchk.txt 2>&1 || { cat refusal-coqchk.txt >&2; exit 1; }
        sha256sum -c submitted.sha256
        sha256sum -c dependencies.sha256
        sha256sum source.zig AtomaProof.vo ./*.v ./*.vo assumptions.stderr ../refusal.log \
            refusal-assumptions.txt refusal-coqchk.txt > refusal.sha256
    )
    printf 'TRANSLATION-FALSIFIER-KILLED %s (%s)\n' "$(basename "$case_dir")" "$verdict"
}

wrong_model_control() {
    local source=$1 case_dir="$work/$2" verdict=$3
    local correct="$work/advance-five/replay"
    mkdir "$case_dir"
    "$ATOMA" source-coq "$source" > "$case_dir/actual-model.v"
    "$ATOMA" source-coq-audit "$source" > "$case_dir/actual-audit.v"
    # Preserve the true source marker while substituting the self-consistent
    # advance-five model and its audit. A digest difference cannot kill it.
    {
        head -n 1 "$case_dir/actual-model.v"
        tail -n +2 "$correct/AtomaProof.v"
    } > "$case_dir/wrong-model.v"
    {
        head -n 1 "$case_dir/actual-audit.v"
        tail -n +2 "$correct/Audit.v"
    } > "$case_dir/wrong-audit.v"
    CONTROL_MODEL="$case_dir/wrong-model.v" CONTROL_AUDIT="$case_dir/wrong-audit.v" \
        ATOMA="$work/paired-emitter" bash "$replay" "$source" "$case_dir/wrong-model.v" "$case_dir/replay"
    expect_refusal "$case_dir" "$case_dir/replay/source.zig" "$case_dir/replay/AtomaProof.vo" "$verdict"
    (cd "$case_dir/replay" && sha256sum -c inputs.sha256)
}

wrong_model_control "$pilot/advance-five-wrong-body.zig" wrong-body 'Some (false, true)'
cat > "$work/wrong-contract.zig" <<'ZIG'
/// @ensures result == value +% 4
export fn advance_five(value: u8) callconv(.c) u8 {
    return (value +% 253) +% 8;
}
ZIG
wrong_model_control "$work/wrong-contract.zig" wrong-contract 'Some (true, false)'
mkdir "$work/unsupported"
expect_refusal "$work/unsupported" "$pilot/advance-five-unsupported.zig" \
    "$work/advance-five/replay/AtomaProof.vo" 'None'

echo 'TRANSLATION GATE PASS: validated raw bytes, equivalent edit, and three independent refusals; INCOMPLETE'

native="$root/scripts/atoma-native-byte.sh"
source "$native"
for case_name in advance-five nudge; do
    case_dir="$work/$case_name"
    bash "$native" check "$case_dir/translation" "$case_dir/native"
    # Match the executable mode of downloaded GitHub Actions artifacts.
    chmod a-x "$case_dir/native/native-observer"
    bash "$native" replay "$case_dir/native" > "$case_dir/native-replay.log" 2>&1 \
        || { cat "$case_dir/native-replay.log" >&2; exit 1; }
done

expect_native_refusal() {
    local out=$1 reason=$2
    if native_prove "$out" > "$out/refusal.log" 2>&1; then
        echo "FAIL native proof accepted $(basename "$out")" >&2
        exit 1
    fi
    grep -Fxq "NATIVE-BYTE-REFUSED: $reason" "$out/refusal.log" \
        || { cat "$out/refusal.log" >&2; return 1; }
    [[ ! -e $out/receipt.json && ! -e $out/U8Native.vo ]]
}

check_native_counterexample() (
    local out=$1 input=$2 actual=$3 expected=$4
    cd "$out"
    cat > NativeRefusal.v <<COQ
From Coq Require Import List.
Require AtomaProof NativeTrace SourceBytes U8Source U8Translation.
Theorem native_counterexample :
  option_map fst (U8Source.parse_named SourceBytes.bytes) = Some NativeTrace.symbol /\\
  nth_error NativeTrace.bytes $input = Some $actual /\\
  AtomaProof.body $input = $expected /\\ $actual <> $expected.
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity | discriminate].
Qed.
Print Assumptions native_counterexample.
COQ
    timeout -k 5 120 "$COQC" -q -Q . '' NativeRefusal.v > refusal-assumptions.txt 2> refusal-assumptions.stderr \
        || { cat refusal-assumptions.stderr >&2; exit 1; }
    [[ $(grep -c '^Closed under the global context$' refusal-assumptions.txt) == 1 ]]
    if grep -q '^Axioms:' refusal-assumptions.txt; then
        native_fail 'axioms in native refusal theorem closure'
    fi
    timeout -k 5 120 "$COQCHK" -silent -Q . '' ScalarSource U8Source SourceBytes AtomaProof \
        U8Translation NativeTrace NativeRefusal > refusal-coqchk.txt 2>&1
    sha256sum -c accepted.sha256 native-build.sha256 build-source.sha256 raw-trace.sha256 compiled-trace.sha256 \
        > refusal-recheck.txt
    sha256sum trace.bin NativeTrace.{v,vo} NativeRefusal.{v,vo} refusal.log refusal-assumptions.{txt,stderr} \
        refusal-coqchk.txt refusal-recheck.txt > refusal.sha256
    printf 'NATIVE-BYTE-FALSIFIER-KILLED %s input=%s actual=%s expected=%s\n' \
        "$(basename "$out")" "$input" "$actual" "$expected"
)

base_translation="$work/advance-five/translation"
bad_object="$work/native-wrong-object"
native_prepare "$base_translation" "$bad_object"
cp -- "$pilot/advance-five-wrong-body.zig" "$bad_object/mutant.zig"
native_build "$bad_object" mutant.zig
native_observe "$bad_object"
semantic_refusal='trace or export does not agree with the validated model and source'
expect_native_refusal "$bad_object" "$semantic_refusal"
check_native_counterexample "$bad_object" 0 4 5

# Test the imported capture independently of the executable. Leave every
# earlier row unchanged so the last row is necessary for the proof.
bad_trace="$work/native-changed-trace"
short_trace="$work/native-short-trace"
native_prepare "$base_translation" "$bad_trace"
native_build "$bad_trace" source.zig
native_observe "$bad_trace"
cp -a -- "$bad_trace" "$short_trace"
printf '\005' | dd of="$bad_trace/trace.bin" bs=1 seek=255 conv=notrunc status=none
expect_native_refusal "$bad_trace" "$semantic_refusal"
check_native_counterexample "$bad_trace" 255 5 4
truncate -s 255 "$short_trace/trace.bin"
expect_native_refusal "$short_trace" 'trace must contain exactly 256 bytes'
[[ ! -e $short_trace/NativeTrace.vo ]]
echo 'NATIVE-BYTE-FALSIFIER-KILLED short trace (255 bytes)'

control_scratch=$(mktemp -d)
trap 'rm -rf -- "$control_scratch"' EXIT
cp -a -- "$base_translation" "$control_scratch/model-swap"
cp -- "$work/nudge/translation/AtomaProof.vo" "$control_scratch/model-swap/AtomaProof.vo"
if native_prepare "$control_scratch/model-swap" "$work/native-cross-model" \
    > "$work/native-cross-model.log" 2>&1; then
    echo 'FAIL native preparation accepted a different compiled model' >&2
    exit 1
fi
grep -Fxq 'AtomaProof.vo: FAILED' "$work/native-cross-model.log"
grep -Fxq 'NATIVE-BYTE-REFUSED: translation inputs changed' "$work/native-cross-model.log"
[[ ! -e $work/native-cross-model/receipt.json ]]
echo 'NATIVE-BYTE-FALSIFIER-KILLED substituted compiled model'

expect_archive_refusal() {
    local name=$1 baseline=$2 file=$3 replacement=$4
    local archive="$control_scratch/$name"
    cp -a -- "$baseline" "$archive"
    cp -- "$replacement" "$archive/$file"
    if bash "$native" replay "$archive" > "$work/$name.log" 2>&1; then
        echo "FAIL native replay accepted $name" >&2
        exit 1
    fi
    grep -Fxq "$file: FAILED" "$work/$name.log"
    grep -Fxq 'NATIVE-BYTE-REFUSED: archived inputs changed' "$work/$name.log"
    ! grep -q '^NATIVE-BYTE-REPLAYED:' "$work/$name.log"
    printf 'NATIVE-BYTE-FALSIFIER-KILLED %s\n' "$name"
}
expect_archive_refusal native-stale-source "$work/nudge/native" source.zig "$work/comment-change/translation/source.zig"
expect_archive_refusal native-stale-binary "$work/advance-five/native" native-observer "$bad_object/native-observer"

sed 's/export fn advance_five(/export fn _start(/' "$pilot/advance-five.zig" > "$work/reserved.zig"
check_translation "$work/reserved.zig" reserved-export
reserved="$work/reserved-export/native"
if bash "$native" check "$work/reserved-export/translation" "$reserved" > "$work/reserved-export.log" 2>&1; then
    echo 'FAIL native observer accepted its own entry point as the subject' >&2
    exit 1
fi
grep -Fxq 'NATIVE-BYTE-REFUSED: export _start is reserved for the native observer entry point' "$work/reserved-export.log" \
    || { cat "$work/reserved-export.log" >&2; exit 1; }
[[ ! -e $reserved/receipt.json && ! -e $reserved/observer.o ]]
echo 'NATIVE-BYTE-FALSIFIER-KILLED observer entry collision after successful source translation'

echo 'NATIVE BYTE GATE PASS: both exports replayed and seven controls refused; INCOMPLETE'
