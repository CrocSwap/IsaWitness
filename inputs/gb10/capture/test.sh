#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run on the reference GB10 host with the full CPU set.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mkdir -p .lake/host
d=$(mktemp -d .lake/host/test-el0.XXXXXXXX)
trap 'rm -rf -- "$d"' EXIT
mkdir -p "$d/inputs/gb10"
cp -R inputs/gb10/capture "$d/inputs/gb10/"
cd "$d"
check=inputs/gb10/capture/check.sh
file=.lake/host/gb10/id-registers.tsv
"$check"
test -f "$file"
cp "$file" saved
pin=inputs/gb10/capture/expected.sha256
cp "$pin" original
printf '%064d  id-registers.tsv\n' 0 >"$pin"
if "$check"; then exit 1; fi
cmp saved "$file"
mv original "$pin"
rm "$file"
mkdir "$file"
if "$check"; then exit 1; fi
rmdir "$file"
"$check"
cmp saved "$file"
echo "EL0 capture and both rejection tests passed"
