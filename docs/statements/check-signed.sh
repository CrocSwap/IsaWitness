#!/bin/sh
# Verify docs/statements against the signed manifest SHA256SUMS (Doug D593). new-card/*.lean are stored as *.lean.txt.
cd "$(dirname "$0")" && sed -e 's/ /  /' -e 's#\(new-card/[A-Za-z0-9]*\.lean\)$#\1.txt#' SHA256SUMS | sha256sum -c --quiet \
  && echo "signed set verifies ($(wc -l < SHA256SUMS) files)"
