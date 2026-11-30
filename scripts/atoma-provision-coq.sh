#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Install Coq 8.18.0 for CI from a pinned, sha-checked set of .debs instead of
# a live apt resolve (run 46426329421 failed on security.ubuntu.com 503s).
#
#   atoma-provision-coq.sh <cache-dir> [lock-file]
#   atoma-provision-coq.sh --self-test-bad-sha <cache-dir> [lock-file]
#
# The lock (default ci/coq-8.18.debs.sha256) lists every .deb with its sha256.
# Any missing file, any sha mismatch, a failed install or a wrong coqc version
# is a hard failure. Nothing is installed before every file has been verified.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
default_lock="$here/../ci/coq-8.18.debs.sha256"
primary=http://archive.ubuntu.com/ubuntu
# One fixed snapshot used only when the primary mirror fails for a file.
snapshot=https://snapshot.ubuntu.com/ubuntu/20241001T000000Z

# deb file name -> pool directory (noble amd64; from `apt-cache show` Filename).
declare -A pool=(
    ["coq_8.18.0+dfsg-1build2_amd64.deb"]=pool/universe/c/coq
    ["libcoq-core-ocaml_8.18.0+dfsg-1build2_amd64.deb"]=pool/universe/c/coq
    ["libcoq-stdlib_8.18.0+dfsg-1build2_amd64.deb"]=pool/universe/c/coq
    ["libcompiler-libs-ocaml-dev_4.14.1-1ubuntu1_amd64.deb"]=pool/universe/o/ocaml
    ["libstdlib-ocaml-dev_4.14.1-1ubuntu1_amd64.deb"]=pool/universe/o/ocaml
    ["libstdlib-ocaml_4.14.1-1ubuntu1_amd64.deb"]=pool/universe/o/ocaml
    ["ocaml-base_4.14.1-1ubuntu1_amd64.deb"]=pool/universe/o/ocaml
    ["ocaml-interp_4.14.1-1ubuntu1_amd64.deb"]=pool/universe/o/ocaml
    ["ocaml_4.14.1-1ubuntu1_amd64.deb"]=pool/universe/o/ocaml
    ["libzarith-ocaml_1.13-2build4_amd64.deb"]=pool/universe/o/ocaml-zarith
    ["libfindlib-ocaml_1.9.6-1build4_amd64.deb"]=pool/universe/f/findlib
    ["ocaml-findlib_1.9.6-1build4_amd64.deb"]=pool/universe/f/findlib
)

die() { echo "atoma-provision-coq: FAIL: $*" >&2; exit 1; }

lock_files() { grep -v '^[[:space:]]*#' "$1" | awk 'NF { print $2 }'; }

fetch_one() {
    local f=$1 dir=$2 p=${pool[$1]:-} base
    [[ -n $p ]] || die "no pool path recorded for $f"
    for base in "$primary" "$snapshot"; do
        if curl --fail --silent --show-error --location --proto '=http,https' \
            --connect-timeout 20 --max-time 300 --retry 5 --retry-all-errors \
            -o "$dir/$f.part" "$base/$p/$f"; then
            mv "$dir/$f.part" "$dir/$f"
            return 0
        fi
        echo "atoma-provision-coq: $f unavailable from $base" >&2
    done
    rm -f "$dir/$f.part"
    die "could not download $f from the archive or the snapshot"
}

fetch_missing() {
    local cache=$1 lock=$2 f
    mkdir -p "$cache"
    while read -r f; do
        if [[ -f $cache/$f ]]; then
            echo "cached: $f"
        else
            echo "fetch:  $f"
            fetch_one "$f" "$cache"
        fi
    done < <(lock_files "$lock")
}

# Hard failure on any missing file or mismatch.
verify() {
    local cache=$1 lock=$2
    ( cd "$cache" && sha256sum --check --strict "$lock" )
}

if [[ ${1:-} == --self-test-bad-sha ]]; then
    cache=${2:?usage: $0 --self-test-bad-sha <cache-dir> [lock-file]}
    lock=$(realpath "${3:-$default_lock}")
    cache=$(realpath -m "$cache")
    fetch_missing "$cache" "$lock"
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    bad="$work/bad.sha256"
    # Flip the first hex digit of the first entry (0 <-> 1 always changes it).
    awk '!done && /^[0-9a-f]/ { $0 = (substr($0, 1, 1) == "0" ? "1" : "0") substr($0, 2); done = 1 } { print }' "$lock" > "$bad"
    if cmp -s "$lock" "$bad"; then die "self-test could not corrupt the lock copy"; fi
    victim=$(grep -v '^[[:space:]]*#' "$bad" | awk 'NF { print $2; exit }')
    set +e
    out=$(verify "$cache" "$bad" 2>&1)
    rc=$?
    set -e
    echo "$out"
    # The rejection must be the sha mismatch on the victim, not a side effect
    # such as an unreadable file or a malformed lock line.
    if [[ $rc -ne 0 && $out == *"$victim: FAILED"* && $out != *"open or read"* \
        && $out != *"improperly formatted"* ]]; then
        echo "SELF-TEST PASS: corrupted sha for $victim was rejected (exit $rc)"
        exit 0
    fi
    echo "SELF-TEST FAIL: corrupted sha for $victim was NOT rejected as expected (exit $rc)" >&2
    exit 1
fi

cache=${1:?usage: $0 <cache-dir> [lock-file]}
lock=$(realpath "${2:-$default_lock}")
cache=$(realpath -m "$cache")
[[ -f $lock ]] || die "lock file $lock not found"

fetch_missing "$cache" "$lock"
verify "$cache" "$lock" || die "sha256 verification failed; refusing to install"
mapfile -t debs < <(lock_files "$lock")
(( ${#debs[@]} > 0 )) || die "lock lists no packages"
paths=()
for f in "${debs[@]}"; do paths+=("$cache/$f"); done
sudo dpkg -i "${paths[@]}"
dpkg-query -W coq
ver=$(coqc --version | head -n1)
echo "$ver"
[[ $ver == *"version 8.18.0"* ]] || die "coqc reports '$ver', expected 8.18.0"
echo "atoma-provision-coq: OK"
