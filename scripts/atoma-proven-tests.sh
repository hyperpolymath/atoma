#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Execute a real gate, then submit its observed outcome to the pinned framework.
# A conformant report may describe a FAILED run: preserve the command's status.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pin=$(cat "$root/verification/atoma/proven-tests-framework.rev")
[[ $pin =~ ^[0-9a-f]{40}$ ]] || { echo 'invalid framework pin' >&2; exit 2; }
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -lt 5 || $4 != -- ]]; then
    echo 'usage: atoma-proven-tests.sh FRAMEWORK_DIR NEW_OUTPUT_DIR GROUP -- COMMAND [ARG...]' >&2
    exit 2
fi
framework=$1
out=$2
group=$3
shift 4
[[ $group =~ ^[a-z][a-z0-9-]*$ ]] || { echo 'invalid group name' >&2; exit 2; }
for tool in git jq python3 date sha256sum tee; do
    command -v "$tool" >/dev/null || { echo "missing report dependency: $tool" >&2; exit 2; }
done
framework=$(cd "$framework" && pwd) || { echo 'framework directory is missing' >&2; exit 2; }
emitter=integrations/contract/proven-tests/downstream/emit_report.py
validator=integrations/contract/check_contract.py
check_framework() {
    [[ $(git -C "$framework" rev-parse HEAD) == "$pin" ]] &&
        [[ -z $(git -C "$framework" status --porcelain --untracked-files=all) ]] &&
        [[ -f $framework/$emitter && -f $framework/$validator ]]
}
check_framework || { echo 'framework checkout is missing, dirty or not the exact pinned revision' >&2; exit 2; }
# Refuse stale reports, including a previous success left by an interrupted run.
[[ ! -e $out ]] || { echo "output already exists: $out" >&2; exit 2; }
mkdir -p "$out"
out=$(cd "$out" && pwd)
jq -n --args '$ARGS.positional' -- "$@" > "$out/command.json"
{
    printf 'framework_commit=%s\n' "$pin"
    printf 'subject_commit=%s\n' "$(git rev-parse HEAD)"
    printf 'group=%s\n' "$group"
    git status --porcelain
    sha256sum "$framework/$emitter" "$framework/$validator"
} > "$out/environment.txt"
start=$(date +%s%N)
set +e
"$@" 2>&1 | tee "$out/execution.log"
pipeline=("${PIPESTATUS[@]}")
set -e
stop=$(date +%s%N)
rc=${pipeline[0]}
[[ ${pipeline[1]} == 0 ]] || { echo 'could not capture execution evidence' >&2; exit 2; }
[[ $start =~ ^[0-9]+$ && $stop =~ ^[0-9]+$ && $stop -ge $start ]] || {
    echo 'invalid execution clock' >&2; exit 2;
}
duration_ms=$(((stop - start) / 1000000))
printf '%s\n' "$rc" > "$out/exit-status.txt"
check_framework || { echo 'framework changed during execution' >&2; exit 2; }
outcome=failed
[[ $rc != 0 ]] || outcome=passed
if [[ $rc == 2 || $rc -ge 126 ]]; then outcome=error; fi
jq -n --arg group "$group" --arg outcome "$outcome" --argjson rc "$rc" \
    --argjson duration "$duration_ms" --arg now "$(date -u +%Y-%m-%dT%H:%M:%SZ)" \
    --arg pin "$pin" '{
      suite: "atoma-executed-gates", generated_at: $now,
      toolchain: {report_framework_commit: $pin}, cat_aspect_cells: 238,
      tests: [{module: "Atoma.executed-gates", name: $group, line: 0,
        category: "Contract", aspect: "Safety", tier: "Unproven",
        outcome: $outcome, duration_ms: $duration,
        message: ("Executed command exit " + ($rc|tostring) + "; see execution.log and command.json"),
        fixture_obligation: "Fixtures",
        silence: {source: "RuntimeConstructed", description: (if $rc == 0 then "Observed gate completed with exit zero; raw command and output are retained." else "Gate did not complete successfully: this run supplies no passing silence observation; see retained command and output." end)},
        firing: {source: "RuntimeConstructed", defect_class: "A nonzero gate status must remain failed/error even if its report is conformant; exercised by tests/atoma-proven-tests-contract.sh."}
      }]
    }' > "$out/executed-facts.json"
python3 "$framework/$emitter" "$out/executed-facts.json" "$out/proven-run-report.json"
python3 "$framework/$validator" validate-file "$out/proven-run-report.json" proven-tests \
    | tee "$out/conformance.log"
sha256sum "$out/command.json" "$out/execution.log" "$out/exit-status.txt" \
    "$out/environment.txt" "$out/executed-facts.json" "$out/proven-run-report.json" \
    "$out/conformance.log" > "$out/SHA256SUMS"
exit "$rc"
