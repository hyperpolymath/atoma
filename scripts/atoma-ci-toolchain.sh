#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Bounded CI provisioning deviation; see docs/decisions/ATOMA-TOOLCHAIN.adoc.
#
# Agda and Chez come from pinned, sha-checked .debs (ci/*.debs.sha256), not a
# live apt resolve. The Idris2 install prefix is built once from the pinned
# commit and then restored from actions/cache; every restore is re-verified
# against idris2.manifest.sha256 and the exact `idris2 --version`.
#
# Environment: RUNNER_TEMP, GITHUB_PATH (required);
#   ATOMA_IDRIS_CACHE_HIT=true  the workflow's Idris prefix cache step hit
#   ATOMA_AGDA_DEB_DIR, ATOMA_CHEZ_DEB_DIR  .deb cache dirs (defaults below)
set -euo pipefail
: "${RUNNER_TEMP:?GitHub runner scratch directory required}"
: "${GITHUB_PATH:?GitHub PATH file required}"
task="$RUNNER_TEMP/atoma-toolchain"
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
idris_commit=b6cbc25d5cd2ef2a250556266fd7b68dfc360f8b
agda_debs=${ATOMA_AGDA_DEB_DIR:-$RUNNER_TEMP/atoma-agda-debs}
chez_debs=${ATOMA_CHEZ_DEB_DIR:-$RUNNER_TEMP/atoma-chez-debs}
mkdir -p "$task"
cd "$task"

# Preinstalled on the hosted runner image; apt only if one is missing.
if ! dpkg -s build-essential curl ca-certificates unzip xz-utils >/dev/null 2>&1; then
    sudo apt-get update
    sudo apt-get install -y --no-install-recommends build-essential curl ca-certificates unzip xz-utils
fi
bash "$root/scripts/atoma-provision-agda.sh" "$agda_debs"
bash "$root/scripts/atoma-provision-debs.sh" "$root/ci/idris2-chez.debs.sha256" "$chez_debs" -- \
    bash -c 'command -v scheme >/dev/null && dpkg-query -W -f="\${Version}\n" chezscheme | grep -Fx "9.5.8+dfsg-1"'
bash "$root/scripts/atoma-download-zig.sh" "$task"
curl --proto '=https' --proto-redir '=https' -fL --retry 3 https://github.com/Z3Prover/z3/releases/download/z3-4.13.3/z3-4.13.3-x64-glibc-2.35.zip -o z3.zip
echo '32c7377026733c9d7b33c21cd77a68f50ba682367207b031a6bfd80140a8722f  z3.zip' | sha256sum -c -
unzip -q z3.zip
echo "$task/z3-4.13.3-x64-glibc-2.35/bin" >> "$GITHUB_PATH"

if [[ ${ATOMA_IDRIS_CACHE_HIT:-} == true ]]; then
    echo "Idris2 prefix restored from cache; re-verifying (manifest and version)"
    bash "$root/scripts/atoma-idris-prefix.sh" verify "$task/idris2"
else
    echo "Idris2 prefix cache miss; building commit $idris_commit"
    rm -rf "$task/idris2" "$task/Idris2"
    git init Idris2
    git -C Idris2 remote add origin https://github.com/idris-lang/Idris2.git
    git -C Idris2 fetch --depth 1 origin "$idris_commit"
    git -C Idris2 checkout --detach FETCH_HEAD
    [[ $(git -C Idris2 rev-parse HEAD) == "$idris_commit" ]]
    make -C Idris2 bootstrap SCHEME=scheme PREFIX="$task/idris2" -j2
    make -C Idris2 install PREFIX="$task/idris2"
    bash "$root/scripts/atoma-idris-prefix.sh" assert-version "$task/idris2/bin/idris2"
    bash "$root/scripts/atoma-idris-prefix.sh" write-manifest "$task/idris2"
    bash "$root/scripts/atoma-idris-prefix.sh" verify "$task/idris2"
fi
echo "$task/idris2/bin" >> "$GITHUB_PATH"
dpkg-query -W agda-bin chezscheme libgmp-dev
