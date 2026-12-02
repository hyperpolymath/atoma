#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Manifest and version checks for the cached Idris2 install prefix.
#
#   atoma-idris-prefix.sh write-manifest <prefix>   (at build time)
#   atoma-idris-prefix.sh verify <prefix>           (on every cache hit)
#   atoma-idris-prefix.sh assert-version <idris2>
#   atoma-idris-prefix.sh --self-test
#
# Trust-on-first-build: the manifest is written by the job that built the
# prefix and cached beside it. `verify` catches corruption, partial restores and
# an altered/added/removed file; it does NOT catch a tampered cache entry that
# carries a matching manifest (see docs/decisions/ATOMA-TOOLCHAIN.adoc).
set -euo pipefail

me=atoma-idris-prefix
manifest=idris2.manifest.sha256
expected_version='Idris 2, version 0.8.0-b6cbc25d5'

die() { echo "$me: FAIL: $*" >&2; exit 1; }

prefix_files() { ( cd "$1" && find . -type f ! -name "$manifest" | LC_ALL=C sort ); }

write_manifest() {
    local p=$1 tmp
    [[ -d $p ]] || die "prefix $p not found"
    [[ -z $(find "$p" -type l -print -quit) ]] || die "prefix $p contains a symlink; the manifest does not cover links"
    tmp=$(mktemp); ( cd "$p" && prefix_files . | tr "\n" "\0" | xargs -0 sha256sum ) > "$tmp"
    mv "$tmp" "$p/$manifest"; chmod 0644 "$p/$manifest"
    echo "$me: $manifest ($(wc -l < "$p/$manifest") files):"
    cat "$p/$manifest"
}

assert_version() {
    local got
    got=$("$1" --version) || die "$1 --version failed"
    [[ $got == "$expected_version" ]] || die "idris2 version is '$got', expected '$expected_version'"
    echo "$me: version OK: $got"
}

verify_prefix() {
    local p=$1 listed actual
    [[ -f $p/$manifest ]] || die "$p/$manifest missing (partial restore?)"
    [[ -z $(find "$p" -type l -print -quit) ]] || die "unexpected symlink in $p"
    listed=$(awk '{ print $2 }' "$p/$manifest" | sed 's#^\./##' | LC_ALL=C sort)
    actual=$(prefix_files "$p" | sed 's#^\./##' | LC_ALL=C sort)
    if [[ $listed != "$actual" ]]; then
        diff <(echo "$listed") <(echo "$actual") | sed 's/^/  /' >&2 || true
        die "file list of $p differs from $manifest (missing '<' or extra '>' file)"
    fi
    ( cd "$p" && sha256sum --check --strict "$manifest" ) || die "manifest check failed for $p"
    assert_version "$p/bin/idris2"
}

self_test() {
    local work rc=0 p
    work=$(mktemp -d); trap 'rm -rf "$work"' RETURN
    mkfix() { # <dir> <version string>
        mkdir -p "$1/bin" "$1/lib/idris2-0.8.0"
        printf '#!/bin/sh\necho "%s"\n' "$2" > "$1/bin/idris2"; chmod +x "$1/bin/idris2"
        echo 'module Prelude' > "$1/lib/idris2-0.8.0/Prelude.ttc"
        echo 'module Data.List' > "$1/lib/idris2-0.8.0/List.ttc"
    }
    expect_fail() { # <label> <needle> <dir>
        local out rc2
        set +e; out=$(verify_prefix "$3" 2>&1); rc2=$?; set -e
        echo "$out" | sed 's/^/    /'
        if [[ $rc2 -ne 0 && $out == *"$2"* ]]; then echo "SELF-TEST PASS: $1 rejected (exit $rc2)"
        else echo "SELF-TEST FAIL: $1 NOT rejected for '$2' (exit $rc2)" >&2; rc=1; fi
    }
    p=$work/good; mkfix "$p" "$expected_version"; write_manifest "$p" >/dev/null
    if verify_prefix "$p" >/dev/null 2>&1; then echo "SELF-TEST PASS: untouched prefix verifies (control)"
    else echo "SELF-TEST FAIL: untouched prefix does not verify" >&2; rc=1; fi
    p=$work/altered; cp -a "$work/good" "$p"; echo tampered >> "$p/lib/idris2-0.8.0/Prelude.ttc"
    expect_fail "altered file in Idris prefix" "lib/idris2-0.8.0/Prelude.ttc: FAILED" "$p"
    p=$work/extra; cp -a "$work/good" "$p"; echo x > "$p/lib/idris2-0.8.0/Extra.ttc"
    expect_fail "extra file in Idris prefix" "file list of" "$p"
    p=$work/missing; cp -a "$work/good" "$p"; rm "$p/lib/idris2-0.8.0/List.ttc"
    expect_fail "missing file in Idris prefix" "file list of" "$p"
    p=$work/nomanifest; cp -a "$work/good" "$p"; rm "$p/$manifest"
    expect_fail "prefix without manifest" "missing (partial restore" "$p"
    p=$work/wrongver; mkfix "$p" 'Idris 2, version 0.8.0-deadbeef0'; write_manifest "$p" >/dev/null
    expect_fail "wrong idris2 --version string" "idris2 version is 'Idris 2, version 0.8.0-deadbeef0'" "$p"
    return $rc
}

case ${1:-} in
    write-manifest) write_manifest "${2:?usage: $0 write-manifest <prefix>}" ;;
    verify) verify_prefix "${2:?usage: $0 verify <prefix>}" ;;
    assert-version) assert_version "${2:?usage: $0 assert-version <idris2>}" ;;
    --self-test) self_test ;;
    *) die "usage: $0 write-manifest|verify <prefix> | assert-version <idris2> | --self-test" ;;
esac
