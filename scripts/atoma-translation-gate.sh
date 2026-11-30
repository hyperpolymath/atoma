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
