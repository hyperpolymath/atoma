#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Install agda-bin 2.6.3 for CI from the pinned, sha-checked closure in
# ci/agda-2.6.3.debs.sha256 (a thin wrapper over atoma-provision-debs.sh).
#   atoma-provision-agda.sh <cache-dir>
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
bash "$here/atoma-provision-debs.sh" "$here/../ci/agda-2.6.3.debs.sha256" "${1:?usage: $0 <cache-dir>}" -- \
    bash -c 'agda --version | head -n1 | grep -Fx "Agda version 2.6.3"'
