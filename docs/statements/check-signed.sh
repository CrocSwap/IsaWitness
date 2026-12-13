#!/bin/sh
# Verify docs/statements against the signed manifest SHA256SUMS (Doug D593; new-card/*.lean are stored as
# *.lean.txt) and the pinned vocabulary texts pinned/<v10 path>.txt against PINNED.txt (IsaWitness 952f4b71395).
cd "$(dirname "$0")" || exit 2
sed -e 's/ /  /' -e 's#\(new-card/[A-Za-z0-9]*\.lean\)$#\1.txt#' SHA256SUMS | sha256sum -c --quiet || exit 1
echo "signed set verifies ($(wc -l < SHA256SUMS) files)"
grep -v '^#' PINNED.txt | awk '{print $1 "  pinned/" $3 ".txt"}' | sha256sum -c --quiet || exit 1
echo "pinned texts verify ($(grep -vc '^#' PINNED.txt) files)"
