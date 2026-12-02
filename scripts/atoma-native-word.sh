#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
set -euo pipefail
export LC_ALL=C

root=$(cd "$(dirname "$0")/.." && pwd)
fixtures="$root/examples/atoma/proven-word"
theory="$root/verification/atoma/consumer/coq"
pins="$root/tests/consumer-word"
symbol=atoma_proven_decode_word
flags=(-target x86_64-linux-musl -mcpu=baseline -O Debug -fllvm -fno-lto)
sources=(bits8_decode_word.zig bits8_word.zig)
libraries=(ScalarSource CanonicalWord WordSource AtomaWord NativeWord TraceData AtomaNativeWord NegativeControls)

fail() { echo "NATIVE-WORD-REFUSED: $*" >&2; exit 1; }
digest() { sha256sum -- "$1" | cut -d ' ' -f 1; }
tool() {
    local path
    path=$(command -v "$1") || fail "missing tool $1"
    realpath -- "$path"
}

check_sources() {
    cmp -s -- "$pins/proven.pin" proven.pin &&
        cmp -s -- "$pins/proven-native.sha256" proven-native.sha256 &&
        sha256sum --strict --quiet -c proven-native.sha256 ||
        fail 'Proven revision, decoder or imported encoder differs from the locked snapshot'
}

source_capsule() {
    bash "$root/scripts/atoma-word-capsule.sh" "${sources[@]}"
}

# od exposes every raw byte; assemble literals by spelling hex digits in reverse
# byte order without asking awk to represent a 64-bit integer.
trace_source() {
    local trace=$1 group_index=${2:--1} name=${3:-observed}
    [[ -f $trace && $(wc -c < "$trace") -eq 148490 ]] ||
        fail 'expected exactly 14,849 ten-byte native records'
    od -An -v -w10 -tx1 -- "$trace" | awk -v selected="$group_index" -v name="$name" '
      NF != 10 { bad = 1; exit 1 }
      {
        group = int((NR - 1) / 58)
        position = (NR - 1) % 58
        if (selected >= 0 && group != selected) next
        if (position == 0) {
          if (selected >= 0) printf "Definition %s : list row := [\n", name
          else printf "Definition group_%03d : list row := [\n", group
        }
        printf "  (0x%s%s%s%s%s%s%s%s, 0x%s%s)%s\n",
          $8,$7,$6,$5,$4,$3,$2,$1,$10,$9, (position == 57 || group == 256 ? "]." : ";")
      }
      END {
        if (bad || NR != 14849) exit 1
        if (selected < 0) {
          print "Definition observed : list (list row) := ["
          for (group = 0; group <= 256; group++)
            printf "  group_%03d%s\n", group, (group == 256 ? "]." : ";")
        }
      }'
}

trace_prelude() {
    printf '%s\n' 'From Coq Require Import List NArith.' 'Require Import NativeWord.' \
        'Import ListNotations.' 'Open Scope N_scope.'
}

check_trace_encoding() {
    # Invert the generated literal spelling and compare with the actual capture.
    awk '
      /^  \(0x/ {
        word = substr($0, 6, 16)
        result = substr($0, 26, 4)
        for (i = 15; i > 0; i -= 2) printf "%s", substr(word, i, 2)
        for (i = 3; i > 0; i -= 2) printf "%s", substr(result, i, 2)
      }' TraceData.v | xxd -r -p | cmp -s -- trace.bin - ||
        fail 'trace literals do not round-trip to the captured bytes'
}

zig_build() {
    local log=$1
    shift
    { printf '%q ' "$zig" "$@"; printf '\n'; } >> build-commands.txt
    timeout -k 5 120 "$zig" "$@" > "$log" 2>&1 ||
        { cat "$log" >&2; fail "build failed ($log)"; }
}

inspect_elf() {
    local object=$1 table=$2
    "$elf" --wide --file-header --program-headers --dynamic --syms "$object" > "$table"
    grep -Eq '^ *Class: +ELF64$' "$table" &&
        grep -Eq '^ *Machine: +Advanced Micro Devices X86-64$' "$table" ||
        fail "$object is not ELF64 x86-64"
}

require_definition() {
    awk -v sym="$symbol" '
      $8 == sym && $5 == "GLOBAL" { total++; if ($4 == "FUNC" && $6 == "DEFAULT" && $7 != "UND") defined++ }
      END { exit !(total == 1 && defined == 1) }
    ' "$1" || fail "$1 does not define exactly one global function $symbol"
}

build_and_link() {
    local bridge=$1 prefix=$2
    zig_build "$prefix-bridge.log" build-obj "$bridge" "${flags[@]}" "-femit-bin=$prefix-bridge.o"
    inspect_elf "$prefix-bridge.o" "$prefix-bridge-elf.txt"
    require_definition "$prefix-bridge-elf.txt"
    sha256sum observer.o "$prefix-bridge.o" > "$prefix-link.sha256"
    zig_build "$prefix-link.log" build-exe observer.o "$prefix-bridge.o" "${flags[@]}" -static "-femit-bin=$prefix-observer"
    sha256sum --strict --quiet -c "$prefix-link.sha256" || fail 'link inputs changed'
    inspect_elf "$prefix-observer" "$prefix-observer-elf.txt"
    require_definition "$prefix-observer-elf.txt"
    awk '$1 == "INTERP" || $2 == "(NEEDED)" { dynamic = 1 }
        END { exit dynamic }' "$prefix-observer-elf.txt" || fail "$prefix-observer depends on a dynamic runtime"
}

observe() {
    local executable=$1 trace=$2
    timeout -k 5 30 "./$executable" > "$trace" 2> "$trace.stderr" ||
        { cat "$trace.stderr" >&2; fail "execution of $executable failed"; }
    [[ ! -s $trace.stderr && $(wc -c < "$trace") -eq 148490 ]] || fail "invalid capture from $executable"
}

control_receipt() (
    mkdir controls mixed-source
    cp bridge.zig bits8_word.zig mixed-source/
    sed '/^pub fn decodeWord(/a\    if (raw == ((@as(u64, 1) << 40) | 3)) return 0;' \
        bits8_decode_word.zig > mixed-source/bits8_decode_word.zig
    build_and_link mixed-source/bridge.zig mixed
    observe mixed-observer controls/mixed.bin

    cp trace.bin controls/swapped.bin
    # Exchange only the arguments of the first two refusal records.
    dd if=trace.bin bs=1 skip=20 count=8 status=none |
        dd of=controls/swapped.bin bs=1 seek=10 conv=notrunc status=none
    dd if=trace.bin bs=1 skip=10 count=8 status=none |
        dd of=controls/swapped.bin bs=1 seek=20 conv=notrunc status=none

    cp trace.bin controls/alias.bin
    # Replace result 255 by refusal code 256 on the canonical byte-255 input.
    printf '\000\001' | dd of=controls/alias.bin bs=1 seek=$((255 * 58 * 10 + 8)) conv=notrunc status=none

    head -c 148489 trace.bin > controls/truncated.bin
    if (trace_source controls/truncated.bin) > controls/truncated.log 2>&1; then
        fail 'accepted a truncated trace'
    fi
    grep -Fq 'expected exactly 14,849 ten-byte native records' controls/truncated.log

    cp -- "${sources[@]}" proven.pin proven-native.sha256 controls/
    (
        cd controls
        printf '\n// changed decoder import provenance\n' >> bits8_decode_word.zig
        if (check_sources) > decoder.log 2>&1; then fail 'accepted changed decoder bytes'; fi
        grep -Fq 'differs from the locked snapshot' decoder.log
        cp ../bits8_decode_word.zig .
        printf '\n// changed imported encoder provenance\n' >> bits8_word.zig
        if (check_sources) > encoder.log 2>&1; then fail 'accepted changed imported encoder bytes'; fi
        grep -Fq 'differs from the locked snapshot' encoder.log
    )

    {
        trace_prelude
        trace_source controls/mixed.bin 0 mixed
        trace_source controls/swapped.bin 0 swapped
        trace_source controls/alias.bin 255 alias
        cat <<'COQ'
Lemma mixed_returned_byte :
  nth 57%nat mixed (0, 256) = (1099511627779, 0).
Proof. reflexivity. Qed.
Lemma mixed_rejected : NativeWord.check_group (NativeWord.cases 0) mixed = false.
Proof. vm_compute. reflexivity. Qed.
Lemma refused_input_swap_rejected : NativeWord.check_group (NativeWord.cases 0) swapped = false.
Proof. vm_compute. reflexivity. Qed.
Lemma refusal_alias_rejected : NativeWord.check_group (NativeWord.cases 255) alias = false.
Proof. vm_compute. reflexivity. Qed.
COQ
    } > NegativeControls.v
)

model_capsule() {
    cat <<'COQ'
From Coq Require Import List NArith.
Require Import CanonicalWord WordSource AtomaWord NativeWord TraceData.
Import ListNotations.

Lemma native_observation_accepted : NativeWord.check TraceData.observed = true.
Proof. vm_compute. reflexivity. Qed.

Theorem native_trace_model :
  TraceData.observed = map (map NativeWord.expected_row) NativeWord.corpus.
Proof. apply NativeWord.check_sound. exact native_observation_accepted. Qed.

Theorem native_trace_source : forall raw result,
  In (raw, result) (concat TraceData.observed) ->
  WordSource.run decoder_bytes encoder_bytes raw = Some (CanonicalWord.decode raw) /\
  result = NativeWord.wire_result (CanonicalWord.decode raw).
Proof.
  intros raw result H.
  exact (NativeWord.check_source decoder_bytes encoder_bytes TraceData.observed
    raw result source_accepted native_observation_accepted H).
Qed.

Print Assumptions native_trace_model.
Print Assumptions native_trace_source.
COQ
}

compile_coq() {
    local module=$1
    timeout -k 5 180 "$coqc" -q -Q . '' "$module.v" > "$module.log" 2>&1 ||
        { cat "$module.log" >&2; fail "Coq rejected $module"; }
}

kernel_check() {
    timeout -k 5 180 "$coqchk" -silent -Q . '' "${libraries[@]}"
}

receipt() {
    jq -cnS --arg revision "$(cat proven.pin)" --arg manifest "$(digest inputs.sha256)" \
        --arg decoder "$(digest "${sources[0]}")" --arg encoder "$(digest "${sources[1]}")" \
        --arg executable "$(digest native-observer)" --arg trace "$(digest trace.bin)" \
        --arg proof "$(digest AtomaNativeWord.vo)" --arg symbol "$symbol" '
      {schema:"atoma.native.proven-word/1",status:"INCOMPLETE",
       proven_revision:$revision,decoder_sha256:$decoder,encoder_sha256:$encoder,
       executable_sha256:$executable,trace_sha256:$trace,proof_sha256:$proof,manifest_sha256:$manifest,
       scope:"ordered observed calls through a test C ABI to Proven decodeWord",
       inputs_checked:14849,canonical_inputs:256,refused_inputs:14593,record_bytes:10,byte_order:"little",
       export_symbol:$symbol,refusal_code:256,zig_version:"0.15.2",target:"x86_64-linux-musl",
       cpu:"baseline",mode:"Debug",linkage:"static",lto:false,
       coqchk:"checked",assumptions:[],all_u64_native_refinement:"unproved",
       compiler_refinement:"unproved",foreign_abi_refinement:"unproved",refc_runtime_refinement:"unproved"}'
}

check() (
    local revision module
    mkdir -- "$1" || fail 'evidence directory must be new'
    cd "$1"
    [[ $(uname -sm) == 'Linux x86_64' ]] || fail 'Linux x86-64 execution is required'
    uname -sm > host.txt
    "$zig" version > zig-version.txt
    [[ $(cat zig-version.txt) == 0.15.2 ]] || fail 'Zig 0.15.2 required'
    "$coqc" --version > coq-version.txt
    "$elf" --version > readelf-version.txt
    printf '%s  %s\n' "$(digest "$zig")" zig "$(digest "$elf")" readelf \
        "$(digest "$coqc")" coqc "$(digest "$coqchk")" coqchk > tool-digests.txt

    cp -- "$pins/"{proven.pin,proven-native.sha256} .
    revision=$(cat proven.pin)
    [[ $revision =~ ^[0-9a-f]{40}$ ]] || fail 'expected a full Proven commit pin'
    for source in "${sources[@]}"; do
        curl --proto '=https' --proto-redir '=https' -fL --retry 2 --connect-timeout 20 --max-time 120 \
            "https://raw.githubusercontent.com/hyperpolymath/proven/$revision/ffi/zig/src/refc/$source" -o "$source"
    done
    check_sources
    cp -- "$fixtures/"{bridge,observer}.zig "$theory/"{ScalarSource,CanonicalWord,WordSource,NativeWord}.v .
    cp -- "$root/scripts/atoma-native-word.sh" gate.sh
    source_capsule > AtomaWord.v
    for module in ScalarSource CanonicalWord WordSource AtomaWord NativeWord; do compile_coq "$module"; done
    [[ $(grep -cx 'Closed under the global context' AtomaWord.log) -eq 2 ]] || fail 'source assumptions audit failed'
    sha256sum -- proven.pin proven-native.sha256 "${sources[@]}" {bridge,observer}.zig gate.sh \
        {ScalarSource,CanonicalWord,WordSource,AtomaWord,NativeWord}.{v,vo,log} > source-inputs.sha256

    zig_build observer-build.log build-obj observer.zig "${flags[@]}" -femit-bin=observer.o
    inspect_elf observer.o observer-elf.txt
    awk -v sym="$symbol" '
      $8 == sym && $5 == "GLOBAL" { total++; if ($7 == "UND") undefined++ }
      $8 == "_start" && $4 == "FUNC" && $5 == "GLOBAL" && $7 != "UND" { start++ }
      END { exit !(total == 1 && undefined == 1 && start == 1) }
    ' observer-elf.txt || fail 'observer must define _start and import the bridge symbol'
    build_and_link bridge.zig native
    sha256sum native-observer > executable.sha256
    observe native-observer trace.bin
    { trace_prelude; trace_source trace.bin; } > TraceData.v
    check_trace_encoding
    model_capsule > AtomaNativeWord.v
    control_receipt
    sha256sum trace.bin trace.bin.stderr {TraceData,AtomaNativeWord,NegativeControls}.v > trace-inputs.sha256

    for module in TraceData AtomaNativeWord NegativeControls; do compile_coq "$module"; done
    [[ $(grep -cx 'Closed under the global context' AtomaNativeWord.log) -eq 2 ]] ||
        fail 'native assumptions audit failed'
    ! grep -q '^Axioms:' AtomaNativeWord.log || fail 'axioms in native theorem closure'
    kernel_check > coqchk.log 2>&1 || { cat coqchk.log >&2; fail 'kernel check failed'; }
    sha256sum --strict --quiet -c source-inputs.sha256 native-link.sha256 mixed-link.sha256 \
        executable.sha256 trace-inputs.sha256 || fail 'inputs changed during execution or proof'
    [[ $(digest "$zig") == "$(awk '$2 == "zig" {print $1}' tool-digests.txt)" ]] ||
        fail 'Zig executable changed during the check'
    cat source-inputs.sha256 native-link.sha256 mixed-link.sha256 executable.sha256 trace-inputs.sha256 > inputs.sha256
    sha256sum -- {source-inputs,native-link,mixed-link,executable,trace-inputs}.sha256 \
        host.txt zig-version.txt coq-version.txt readelf-version.txt tool-digests.txt build-commands.txt \
        observer-{build.log,elf.txt} {native,mixed}-{bridge.log,bridge-elf.txt,link.log,observer-elf.txt} \
        mixed-source/* mixed-observer controls/* {TraceData,AtomaNativeWord,NegativeControls}.{log,vo} \
        coqchk.log >> inputs.sha256
    sha256sum --strict --quiet -c inputs.sha256 || fail 'inputs changed before receipt'
    receipt > receipt.json.tmp
    mv -- receipt.json.tmp receipt.json
    echo 'NATIVE-WORD-CHECKED: kernel-checked 14,849 ordered observations; INCOMPLETE'
)

replay() (
    local scratch
    cd "$1"
    [[ $(uname -sm) == 'Linux x86_64' ]] || fail 'Linux x86-64 execution is required'
    sha256sum --strict --quiet -c inputs.sha256 || fail 'archive digest mismatch'
    check_sources
    cmp -s -- gate.sh "$root/scripts/atoma-native-word.sh" &&
        cmp -s -- bridge.zig "$fixtures/bridge.zig" &&
        cmp -s -- observer.zig "$fixtures/observer.zig" ||
        fail 'archive requires the matching Atoma checkout'
    source_capsule | cmp -s -- AtomaWord.v - || fail 'archived source capsule differs from original sources'
    { trace_prelude; trace_source trace.bin; } | cmp -s -- TraceData.v - || fail 'archived Coq data differs from raw trace'
    check_trace_encoding
    model_capsule | cmp -s -- AtomaNativeWord.v - || fail 'archived native capsule changed'
    receipt | cmp -s -- receipt.json - || fail 'archive receipt mismatch'
    kernel_check || fail 'archived kernel check failed'
    scratch=$(mktemp -d)
    trap 'rm -f -- "$scratch/native-observer" "$scratch/trace.bin" "$scratch/trace.bin.stderr"; rmdir -- "$scratch"' EXIT
    cp -- native-observer "$scratch/"
    cmp -s -- native-observer "$scratch/native-observer" || fail 'replay executable copy changed'
    chmod u+x "$scratch/native-observer"
    (cd "$scratch"; observe native-observer trace.bin)
    cmp -s -- trace.bin "$scratch/trace.bin" || fail 'archived executable produced a different trace'
    sha256sum --strict --quiet -c inputs.sha256 || fail 'archive changed during replay'
    echo 'NATIVE-WORD-REPLAYED: archived executable reproduced all 14,849 observations; INCOMPLETE'
)

[[ $# == 2 ]] || fail 'usage: atoma-native-word.sh {check NEW_DIRECTORY|replay TRUSTED_DIRECTORY}'
coqchk=$(tool "${COQCHK:-coqchk}")
case "$1" in
    check)
        zig=$(tool "${ZIG:-zig}")
        elf=$(tool readelf)
        coqc=$(tool "${COQC:-coqc}")
        check "$2"
        ;;
    replay) replay "$2" ;;
    *) fail 'expected check or replay' ;;
esac
