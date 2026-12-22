#!/bin/bash
# model/sources/regen.sh OUTDIR
# Regenerate the ArmFull Sail model from the pinned sources in this directory, then apply the
# pinned post-passes and compare against the committed model. See README.md.
#
# Required env:
#   SAIL_SRC  a Sail tree at upstream 3df54034910b31a1e00d948ee965b2e9603d68e0 with
#             generator/0001-armcert-lean-backend.patch applied (git apply), built with
#             `dune build --release src/bin/sail.exe src/sail_lean_backend/sail_plugin_lean.cmxs`
#             in a toolchain matching generator/sail-toolchain.export (Sail SDK: OCaml 5.4.1, Z3 5.1.0
#             on PATH).
# Optional env (all three proven output-neutral, RECON-LOG R3d-t = R3d-u byte for byte):
#   Z3_CACHE      a warm --memo-z3-path file to start from (copied, never written)
#   OCAMLRUNPARAM e.g. s=8M,o=200
#   SAIL_WRAP     command prefix for resource controls, e.g. "systemd-run --user --scope ... nice -n 19"
# Output: OUTDIR/raw/ArmFull (generator output), OUTDIR/post (post-passed ArmFull + Sail runtime),
#         OUTDIR/check.json (comparison with model/CANONICAL-SOURCES.sha256 and ACCEPTANCE.json).
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$SRC/../.." && pwd)
[ $# -eq 1 ] || { echo "usage: $0 OUTDIR" >&2; exit 2; }
mkdir -p "$1"; OUT=$(cd "$1" && pwd)
: "${SAIL_SRC:?set SAIL_SRC (see header)}"
SAIL=$SAIL_SRC/_build/default/src/bin/sail.exe
export SAIL_DIR=$SAIL_SRC
export SAIL_PLUGIN_DIR=$SAIL_SRC/_build/default/src/sail_lean_backend
unset SAIL_SPLIT_DEBUG

# 1. Reconstruct and verify the pinned runtime before checking the complete manifest.
"$REPO/scripts/fetch-lean-sail"
(cd "$SRC" && sha256sum --quiet --strict -c SOURCE-MANIFEST.sha256)

# 2. Inputs: frozen C47 tree + patches in series order. Run from OUT/work so that generated
#    assert locations cite sail-inputs/NN-*.sail, as in v9.
rm -rf "$OUT/work" "$OUT/raw" "$OUT/post"
mkdir -p "$OUT/work" "$OUT/raw" "$OUT/post"
cp -a "$SRC/inputs/sail-inputs" "$OUT/work/"
grep -v -e '^#' -e '^$' "$SRC/patches/series" | while read -r p; do
  (cd "$OUT/work" && patch -p0 -s --no-backup-if-mismatch -i "$SRC/patches/$p")
done
(cd "$OUT/work" && find sail-inputs -name '*.orig' -o -name '*.rej' | grep . && exit 3 || true)

# 3. Generator. Files 25-31 are splices; 00-24 are ordinary inputs in name order.
SPL=(); ORD=()
for f in $(cd "$OUT/work" && ls sail-inputs/*.sail | sort); do
  case $(basename "$f" | cut -c1-2) in 25|26|27|28|29|30|31) SPL+=(--splice "$f");; *) ORD+=("$f");; esac
done
: > "$OUT/z3.cache"; [ -n "${Z3_CACHE:-}" ] && cp "$Z3_CACHE" "$OUT/z3.cache"
(cd "$OUT/work" && ${SAIL_WRAP:-} "$SAIL" --lean --no-color --dsequential \
  --memo-z3-path "$OUT/z3.cache" --lean-output-dir "$OUT/raw" --lean-lib-path "$REPO/vendor/lean-sail" \
  --lean-import-file "$SRC/import/ArmExtrasFork.lean" -o ArmFull --lean-split-modules 600 \
  --lean-const-width-match --lean-split-dispatch 2500 --lean-split-dispatch-min 12000 \
  "${SPL[@]}" "${ORD[@]}") > "$OUT/generator.log" 2>&1

# 4. Post-passes (three, D553 adds perf_postpass), in this order, on raw ArmFull + the raw lean-sail runtime.
cp -a "$OUT/raw/ArmFull/ArmFull" "$OUT/raw/ArmFull/ArmFull.lean" "$OUT/post/"
cp -a "$SRC/runtime-raw/Sail" "$SRC/runtime-raw/Sail.lean" "$OUT/post/"
python3 "$SRC/postpass/packed_module_postpass.py" "$OUT/post" \
  --meta-import ArmFull/Defs.lean=ArmCert.BuildTools.ExposedRepr \
  --meta-import Sail/Common.lean=ArmCert.BuildTools.ExposedRepr \
  --meta-import Sail/ConcurrencyInterfaceV1.lean=ArmCert.BuildTools.ExposedRepr \
  --meta-import Sail/ConcurrencyInterfaceV1.lean=ArmCert.BuildTools.ExposedHashable \
  --manifest "$OUT/postpass-module.json" > /dev/null
python3 "$SRC/postpass/expose_syntax_postpass.py" "$OUT/post" --manifest "$OUT/postpass-syntax.json" > /dev/null
python3 "$SRC/postpass/perf_postpass.py" "$OUT/post" --manifest "$OUT/postpass-perf.json" > /dev/null

# 5. Compare.
python3 "$SRC/check.py" "$OUT" "$REPO"
