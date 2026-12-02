#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Remote CI preparation only; never removes or repairs an existing checkout.
set -euo pipefail
[[ $# == 1 ]] || { echo 'usage: setup-atoma-proven-tests.sh RUNNER_TEMP_CHECKOUT_DIR' >&2; exit 2; }
root=$(cd "$(dirname "$0")/.." && pwd)
pin=$(cat "$root/verification/atoma/proven-tests-framework.rev")
[[ $pin =~ ^[0-9a-f]{40}$ ]] || { echo 'invalid framework pin' >&2; exit 2; }
command -v git >/dev/null || { echo 'git is required' >&2; exit 2; }
destination=$1
[[ ! -e $destination ]] || { echo 'framework destination already exists' >&2; exit 2; }
git init --quiet "$destination"
git -C "$destination" config core.autocrlf false
git -C "$destination" remote add origin https://github.com/hyperpolymath/proven-tests-and-benches.git
git -C "$destination" fetch --quiet --depth=1 origin "$pin"
git -C "$destination" -c advice.detachedHead=false checkout --quiet --detach FETCH_HEAD
[[ $(git -C "$destination" rev-parse HEAD) == "$pin" ]] || { echo 'framework revision mismatch' >&2; exit 2; }
[[ -z $(git -C "$destination" status --porcelain --untracked-files=all) ]] || { echo 'framework checkout is dirty' >&2; exit 2; }
printf 'Prepared Proven Tests framework %s at %s\n' "$pin" "$destination"
