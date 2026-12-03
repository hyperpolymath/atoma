#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Must-fail fixtures for the pinned Agda / Chez / Idris2 provisioning. Each
# fixture must be rejected for its SPECIFIC reason; a control must pass first.
#   atoma-toolchain-selftest.sh <agda-deb-dir> <chez-deb-dir>
set -uo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
agda_dir=${1:?usage: $0 <agda-deb-dir> <chez-deb-dir>}
chez_dir=${2:?usage: $0 <agda-deb-dir> <chez-deb-dir>}
rc=0
run() { echo "::group::$1"; shift; "$@" || rc=1; echo "::endgroup::"; }
run "(a) agda lock: flipped sha + untouched control" bash "$here/atoma-provision-debs.sh" --self-test-bad-sha "$here/../ci/agda-2.6.3.debs.sha256" "$agda_dir"
run "(b) idris/chez lock: flipped sha + untouched control" bash "$here/atoma-provision-debs.sh" --self-test-bad-sha "$here/../ci/idris2-chez.debs.sha256" "$chez_dir"
run "(c) agda truncated / extra-byte .deb" bash "$here/atoma-provision-debs.sh" --self-test-bad-deb "$here/../ci/agda-2.6.3.debs.sha256" "$agda_dir"
run "(c) chez truncated / extra-byte .deb" bash "$here/atoma-provision-debs.sh" --self-test-bad-deb "$here/../ci/idris2-chez.debs.sha256" "$chez_dir"
run "(d,e) idris prefix altered file and wrong --version" bash "$here/atoma-idris-prefix.sh" --self-test
if [[ $rc -eq 0 ]]; then echo "SELF-TEST PASS: all toolchain must-fail fixtures rejected for their specific reasons"; else echo "SELF-TEST FAIL: at least one fixture did not behave" >&2; fi
exit $rc
