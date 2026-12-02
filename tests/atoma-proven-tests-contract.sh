#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Exercise the evidence boundary remotely; no prover or native build is needed.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
[[ $# == 1 ]] || { echo 'usage: atoma-proven-tests-contract.sh FRAMEWORK_DIR' >&2; exit 2; }
framework=$(cd "$1" && pwd)
root=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
wrapper="$root/scripts/atoma-proven-tests.sh"
run_case() {
    local code=$1 outcome=$2 observed=0
    bash "$wrapper" "$framework" "$scratch/run-$code" "fixture-$code" -- \
        bash -c 'printf "executed fixture %s\n" "$1"; exit "$1"' fixture "$code" || observed=$?
    [[ $observed == "$code" ]]
    jq -e '.entries | length == 1' "$scratch/run-$code/proven-run-report.json" >/dev/null
    jq -e --arg outcome "$outcome" '.entries[0].result.outcome == $outcome and .entries[0].provenance == "Unproven" and .summary.actually_proven == 0' \
        "$scratch/run-$code/proven-run-report.json" >/dev/null
    grep -Fx "executed fixture $code" "$scratch/run-$code/execution.log"
}
run_case 0 passed
run_case 1 failed
run_case 2 error
run_case 127 error
rc=0
bash "$wrapper" "$framework" "$scratch/missing-command" missing-command -- \
    "$scratch/no-such-command" || rc=$?
[[ $rc == 127 ]]
jq -e '.entries[0].result.outcome == "error" and .summary.covered_cells == 0' \
    "$scratch/missing-command/proven-run-report.json" >/dev/null
# A well-formed failed report MUST NOT turn its executed gate green.
jq -e '.summary.failed == 1 and .summary.covered_cells == 0' "$scratch/run-1/proven-run-report.json" >/dev/null
jq -e '.entries[0].fixtures.silence.description | contains("no passing silence observation")' \
    "$scratch/run-1/proven-run-report.json" >/dev/null
# No reuse of old success artifacts, no unexecuted synthetic inputs.
rc=0
bash "$wrapper" "$framework" "$scratch/run-0" stale -- true || rc=$?
[[ $rc == 2 ]]
# The canonical checker must reject invented coverage on an observed failure.
jq '.summary.covered_cells=1 | .summary.lattice_covered=1' "$scratch/run-1/proven-run-report.json" > "$scratch/forged.json"
rc=0
python3 "$framework/integrations/contract/check_contract.py" validate-file "$scratch/forged.json" proven-tests || rc=$?
[[ $rc == 1 ]]
echo 'PASS executed-result reporting: success, failure, setup error, missing command, stale output and forged coverage'
