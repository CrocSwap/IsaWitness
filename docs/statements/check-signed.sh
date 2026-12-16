#!/bin/sh
# Verify docs/statements against every signed manifest: SHA256SUMS (Doug D593), l2/ (D613), l2-D618/ and base-D643/
# (D651), and any later <dir>/SHA256SUMS; each relative to its own directory.
# A signed *.lean file is stored as *.lean.txt (a .lean under docs/ would be a module in no namespace, C2).
# A manifest line is <sha256><one or more spaces>[*]<name>: one space (the early signed sets) or the standard two
# (sha256sum output, e.g. f-datamove-D925), with an optional binary marker; each is normalized to sha256sum -c form.
# --strict: an improperly formatted line fails the check (without it sha256sum skips the line with a warning, so a
# tampered file with a malformed manifest line would pass; reviewer-2 MED-1).
# Also checks the pinned vocabulary texts pinned/<v10 path>.txt against PINNED.txt (IsaWitness 952f4b71395).
cd "$(dirname "$0")" || exit 2
for d in $(find . -name SHA256SUMS -not -path './pinned/*' | sed 's#/SHA256SUMS$##' | sort); do
  (cd "$d" && sed -E -e 's/^([0-9a-f]{64}) +\*?/\1  /' -e 's#(\.lean)$#\1.txt#' SHA256SUMS | sha256sum -c --strict --quiet) || exit 1
  echo "signed set $d verifies ($(wc -l < "$d/SHA256SUMS") files)"
done
grep -v '^#' PINNED.txt | awk '{print $1 "  pinned/" $3 ".txt"}' | sha256sum -c --strict --quiet || exit 1
echo "pinned texts verify ($(grep -vc '^#' PINNED.txt) files)"
