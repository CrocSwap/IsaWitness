#!/bin/sh
# Verify docs/statements against every signed manifest: SHA256SUMS (Doug D593), l2/ (D613), l2-D618/ and base-D643/
# (D651), and any later <dir>/SHA256SUMS; each relative to its own directory.
# A signed *.lean file is stored as *.lean.txt (a .lean under docs/ would be a module in no namespace, C2).
# Also checks the pinned vocabulary texts pinned/<v10 path>.txt against PINNED.txt (IsaWitness 952f4b71395).
cd "$(dirname "$0")" || exit 2
for d in $(find . -name SHA256SUMS -not -path './pinned/*' | sed 's#/SHA256SUMS$##' | sort); do
  (cd "$d" && sed -e 's/ /  /' -e 's#\(\.lean\)$#\1.txt#' SHA256SUMS | sha256sum -c --quiet) || exit 1
  echo "signed set $d verifies ($(wc -l < "$d/SHA256SUMS") files)"
done
grep -v '^#' PINNED.txt | awk '{print $1 "  pinned/" $3 ".txt"}' | sha256sum -c --quiet || exit 1
echo "pinned texts verify ($(grep -vc '^#' PINNED.txt) files)"
