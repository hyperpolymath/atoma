#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
set -euo pipefail
[[ $# == 2 ]]
checkout=$(cd "$1" && pwd)
out=$2
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
registry="$checkout/src/interface/ffi/src"
fixture="$root/tests/consumer-heap/registry-benchmark.zig"
mkdir "$out"
out=$(cd "$out" && pwd)
echo INCOMPLETE > "$out/result.txt"
work=$(mktemp -d)
trap 'status=$?; if ((status)); then echo FAIL > "$out/result.txt"; fi; rm -rf "$work"' EXIT
zig=${ZIG:-zig}
[[ $("$zig" version) == 0.15.2 ]]
git -C "$checkout" rev-parse HEAD > "$out/revision.txt"
sha256sum "$fixture" "$registry"/{registry,registry_state,protocol_tag}.zig > "$out/inputs.sha256"
{ "$zig" version; uname -a; } > "$out/environment.txt"
printf 'caller_mode\tsample\titerations\tcallbacks\telapsed_ns\n' > "$out/samples.tsv"
for mode in Debug ReleaseSafe ReleaseFast ReleaseSmall; do
  "$zig" build-exe -lc -O "$mode" --dep registry -Mroot="$fixture" \
    -Mregistry="$registry/registry.zig" -femit-bin="$work/bench" > "$out/build-$mode.log" 2>&1 \
    || { cat "$out/build-$mode.log" >&2; exit 1; }
  timeout -k 5 60 "$work/bench" >> "$out/samples.tsv"
done
[[ $(wc -l < "$out/samples.tsv") == 13 ]]
sha256sum -c "$out/inputs.sha256" > "$out/input-recheck.txt"
echo PASS > "$out/result.txt"
