#!/bin/sh
# Test of check-signed.sh manifest parsing: a one-space, a two-space and a binary-marker (*) manifest each verify,
# a signed .lean is read as .lean.txt, and a tampered byte in any signed file fails. Runs in a temporary copy.
set -u
here=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d) || exit 2
trap 'rm -rf "$T"' EXIT
cp "$here/check-signed.sh" "$T/"
mkdir -p "$T/pinned/v"; printf 'pinned' > "$T/pinned/v/P.lean.txt"
printf 'pinned2' > "$T/pinned/v/Q.lean.txt"
printf '# sha path v10path\n%s x v/P.lean\n%s x v/Q.lean\n' "$(sha256sum < "$T/pinned/v/P.lean.txt" | cut -c1-64)" \
  "$(sha256sum < "$T/pinned/v/Q.lean.txt" | cut -c1-64)" > "$T/PINNED.txt"
mk() { # dir, name, content, separator
  mkdir -p "$T/$1"; printf '%s' "$3" > "$T/$1/$2"
  f=$2; case "$f" in *.lean.txt) f=${f%.txt} ;; esac
  printf '%s%s%s\n' "$(sha256sum < "$T/$1/$2" | cut -c1-64)" "$4" "$f" >> "$T/$1/SHA256SUMS"
}
mk one a.diff 'alpha' ' '
mk two b.diff 'beta' '  '
mk two b2.diff 'beta2' '  '
mk bin c.diff 'gamma' ' *'
mk lean D.lean.txt 'theorem t : True := trivial' '  '
fail=0
out=$(sh "$T/check-signed.sh" 2>&1) || { echo "FAIL: clean manifests refused: $out"; fail=1; }
for d in one two bin lean; do
  echo "$out" | grep -q "signed set ./$d verifies" || { echo "FAIL: set $d not verified: $out"; fail=1; }
done
for f in one/a.diff two/b.diff bin/c.diff lean/D.lean.txt; do
  cp "$T/$f" "$T/$f.bak"; printf 'X' >> "$T/$f"
  if sh "$T/check-signed.sh" >/dev/null 2>&1; then echo "FAIL: tampered $f accepted"; fail=1; fi
  mv "$T/$f.bak" "$T/$f"
done
# reviewer-2 MED-1 plant: a malformed manifest line (63-hex hash) for a tampered file must not be skipped
cp "$T/two/SHA256SUMS" "$T/two/SUMS.bak"; cp "$T/two/b.diff" "$T/two/b.bak"
sed -E '1s/^([0-9a-f]{63})[0-9a-f]/\1/' "$T/two/SUMS.bak" > "$T/two/SHA256SUMS"; printf 'X' >> "$T/two/b.diff"
if sh "$T/check-signed.sh" >/dev/null 2>&1; then echo "FAIL: malformed line skipped, tampered two/b.diff accepted"; fail=1; fi
mv "$T/two/SUMS.bak" "$T/two/SHA256SUMS"; mv "$T/two/b.bak" "$T/two/b.diff"
# and a malformed pinned line (its file tampered; the other pinned line valid)
cp "$T/PINNED.txt" "$T/PINNED.bak"; cp "$T/pinned/v/P.lean.txt" "$T/P.bak"
sed -E '2s/^([0-9a-f]{63})[0-9a-f]/\1/' "$T/PINNED.bak" > "$T/PINNED.txt"; printf 'X' >> "$T/pinned/v/P.lean.txt"
if sh "$T/check-signed.sh" >/dev/null 2>&1; then echo "FAIL: malformed PINNED line skipped, tampered pinned text accepted"; fail=1; fi
mv "$T/PINNED.bak" "$T/PINNED.txt"; mv "$T/P.bak" "$T/pinned/v/P.lean.txt"
[ $fail = 0 ] && echo "test-check-signed: OK (3 manifest formats + .lean.txt verify; 4 tampered files and 2 malformed lines refused)"
exit $fail
