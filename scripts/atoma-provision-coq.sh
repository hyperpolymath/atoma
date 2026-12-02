#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Install Coq 8.18.0 for CI from the pinned, sha-checked closure in
# ci/coq-8.18.debs.sha256. A thin wrapper over scripts/atoma-provision-debs.sh
# (which holds the fetch / verify / install logic) so existing jobs are unchanged.
#
#   atoma-provision-coq.sh <cache-dir> [lock-file]
#   atoma-provision-coq.sh --self-test-bad-sha <cache-dir> [lock-file]
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
default_lock="$here/../ci/coq-8.18.debs.sha256"
generic="$here/atoma-provision-debs.sh"

coq_version_is_8_18_0() {
    dpkg-query -W coq
    local ver
    ver=$(coqc --version | head -n1)
    echo "$ver"
    [[ $ver == *"version 8.18.0"* ]] || { echo "coqc reports '$ver', expected 8.18.0" >&2; return 1; }
}

if [[ ${1:-} == --self-test-bad-sha ]]; then
    exec bash "$generic" --self-test-bad-sha "${3:-$default_lock}" "${2:?usage: $0 --self-test-bad-sha <cache-dir> [lock-file]}"
fi
cache=${1:?usage: $0 <cache-dir> [lock-file]}
bash "$generic" "${2:-$default_lock}" "$cache" -- bash -c "$(declare -f coq_version_is_8_18_0); coq_version_is_8_18_0"
