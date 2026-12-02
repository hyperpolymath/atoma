#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Install a pinned, sha-checked set of .debs instead of a live apt resolve
# (Coq: run 46426329421 failed on security.ubuntu.com 503s; Agda/Chez: PR #39
# runs 46699206472 and 46792911534 hit the 45-minute limit on apt downloads).
#
#   atoma-provision-debs.sh <lock> <cache-dir> [-- <assertion command...>]
#   atoma-provision-debs.sh --fetch-only <lock> <cache-dir>
#   atoma-provision-debs.sh --verify-only <lock> <cache-dir>
#   atoma-provision-debs.sh --self-test-bad-sha <lock> <cache-dir>
#   atoma-provision-debs.sh --self-test-bad-deb <lock> <cache-dir>
#
# <lock> is `sha256sum` format (comments allowed). Its sibling `<lock minus
# .sha256>.pool` says where each file lives: `snapshot <YYYYMMDDTHHMMSSZ>` and
# `<deb file name> <pool directory>` lines. Flow: fetch what the cache lacks
# (primary mirror with retries, then the fixed snapshot) -> `sha256sum --check
# --strict` of EVERY file -> `dpkg -i` -> every locked version is installed ->
# the caller's assertion command (after `--`) succeeds. Nothing is installed
# before every file has been verified; any failure is fatal.
set -euo pipefail

primary=${ATOMA_DEBS_PRIMARY:-http://archive.ubuntu.com/ubuntu}   # override only to test the snapshot fallback
me=atoma-provision-debs

die() { echo "$me: FAIL: $*" >&2; exit 1; }
lock_files() { grep -v '^[[:space:]]*#' "$1" | awk 'NF { print $2 }'; }
pool_file() { local l=$1; echo "${l%.sha256}.pool"; }
# apt-get download names carry the epoch as %3a; pool file names carry none.
url_name() { sed -E 's/_[0-9]+%3a/_/' <<<"$1"; }

fetch_one() {
    local f=$1 dir=$2 pool=$3 dirpath snap base url
    dirpath=$(awk -v f="$f" '$1 == f { print $2 }' "$pool")
    [[ -n $dirpath ]] || die "no pool path recorded for $f in $pool"
    snap=$(awk '$1 == "snapshot" { print $2 }' "$pool")
    for base in "$primary" "https://snapshot.ubuntu.com/ubuntu/${snap:?no snapshot line in $pool}"; do
        url="$base/$dirpath/$(url_name "$f")"
        if curl --fail --silent --show-error --location --proto '=http,https' \
            --connect-timeout 20 --max-time 300 --retry 5 --retry-all-errors \
            -o "$dir/$f.part" "$url"; then
            mv "$dir/$f.part" "$dir/$f"
            echo "fetched $f from $base"
            return 0
        fi
        echo "$me: $f unavailable from $base" >&2
    done
    rm -f "$dir/$f.part"
    die "could not download $f from the archive or the snapshot"
}

fetch_missing() {
    local cache=$1 lock=$2 pool f
    pool=$(pool_file "$lock")
    [[ -f $pool ]] || die "pool file $pool not found"
    mkdir -p "$cache"
    while read -r f; do
        if [[ -f $cache/$f ]]; then
            echo "cached: $f"
        else
            echo "fetch:  $f"
            fetch_one "$f" "$cache" "$pool"
        fi
    done < <(lock_files "$lock")
}

# Hard failure on any missing file or mismatch.
verify() {
    local cache=$1 lock=$2
    ( cd "$cache" && sha256sum --check --strict "$lock" )
}

# Run verify expecting rejection for $victim; the reason must be that file's
# sha mismatch, not a side effect (unreadable file, malformed lock line).
expect_rejected() {
    local what=$1 cache=$2 lock=$3 victim=$4 out rc
    set +e
    out=$(verify "$cache" "$lock" 2>&1)
    rc=$?
    set -e
    echo "$out"
    if [[ $rc -ne 0 && $out == *"$victim: FAILED"* && $out != *"open or read"* \
        && $out != *"improperly formatted"* ]]; then
        echo "SELF-TEST PASS: $what for $victim was rejected (exit $rc)"
        return 0
    fi
    echo "SELF-TEST FAIL: $what for $victim was NOT rejected as expected (exit $rc)" >&2
    return 1
}

mode=install
case ${1:-} in
    --fetch-only | --verify-only | --self-test-bad-sha | --self-test-bad-deb) mode=${1#--}; shift ;;
esac
lock=$(realpath "${1:?usage: $0 [mode] <lock> <cache-dir> [-- assertion...]}")
cache=$(realpath -m "${2:?usage: $0 [mode] <lock> <cache-dir> [-- assertion...]}")
shift 2
[[ -f $lock ]] || die "lock file $lock not found"

case $mode in
    fetch-only) fetch_missing "$cache" "$lock"; exit 0 ;;
    verify-only) verify "$cache" "$lock"; exit 0 ;;
    self-test-bad-sha)
        fetch_missing "$cache" "$lock"
        work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
        verify "$cache" "$lock" >/dev/null || die "control: the untouched lock does not verify"
        echo "SELF-TEST PASS: untouched lock $(basename "$lock") verifies (control)"
        bad="$work/bad.sha256"
        # Flip the first hex digit of the first entry (0 <-> 1 always changes it).
        awk '!done && /^[0-9a-f]/ { $0 = (substr($0, 1, 1) == "0" ? "1" : "0") substr($0, 2); done = 1 } { print }' "$lock" > "$bad"
        if cmp -s "$lock" "$bad"; then die "self-test could not corrupt the lock copy"; fi
        victim=$(grep -v '^[[:space:]]*#' "$bad" | awk 'NF { print $2; exit }')
        expect_rejected "flipped sha" "$cache" "$bad" "$victim"
        exit $?
        ;;
    self-test-bad-deb)
        fetch_missing "$cache" "$lock"
        work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
        victim=$(lock_files "$lock" | head -n1)
        rc=0
        for kind in truncated extra-byte; do
            tmp="$work/$kind"; mkdir -p "$tmp"
            while read -r f; do ln -s "$cache/$f" "$tmp/$f"; done < <(lock_files "$lock")
            rm "$tmp/$victim"
            cp "$cache/$victim" "$tmp/$victim"
            if [[ $kind == truncated ]]; then truncate -s -1 "$tmp/$victim"; else printf '\0' >> "$tmp/$victim"; fi
            if cmp -s "$cache/$victim" "$tmp/$victim"; then die "self-test could not alter $victim"; fi
            expect_rejected "$kind .deb" "$tmp" "$lock" "$victim" || rc=1
        done
        exit $rc
        ;;
esac

# ---- install ----
assertion=()
if [[ ${1:-} == -- ]]; then shift; assertion=("$@"); fi
fetch_missing "$cache" "$lock"
verify "$cache" "$lock" || die "sha256 verification failed; refusing to install"
mapfile -t debs < <(lock_files "$lock")
(( ${#debs[@]} > 0 )) || die "lock lists no packages"
todo=()
for f in "${debs[@]}"; do
    pkg=$(dpkg-deb -f "$cache/$f" Package); ver=$(dpkg-deb -f "$cache/$f" Version)
    have=$(dpkg-query -W -f='${Version}' "$pkg" 2>/dev/null || true)
    if [[ $have == "$ver" ]]; then
        echo "present: $pkg $ver"
    else
        echo "install: $pkg runner=${have:-none} -> lock=$ver"
        todo+=("$cache/$f")
    fi
done
sudo=(); [[ $(id -u) -eq 0 ]] || sudo=(sudo)
if (( ${#todo[@]} > 0 )); then
    "${sudo[@]}" dpkg -i "${todo[@]}" || die "dpkg -i failed; the locked closure does not install on this image (apt is deliberately not used to resolve it)"
fi
for f in "${debs[@]}"; do
    pkg=$(dpkg-deb -f "$cache/$f" Package); ver=$(dpkg-deb -f "$cache/$f" Version)
    [[ $(dpkg-query -W -f='${Version}' "$pkg") == "$ver" ]] || die "$pkg is not at locked version $ver after install"
done
if (( ${#assertion[@]} > 0 )); then
    "${assertion[@]}" || die "version assertion failed: ${assertion[*]}"
fi
echo "$me: OK ($(basename "$lock"))"
