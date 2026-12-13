#!/bin/sh
# Regenerate IsaWitness/ModelIface/Decode/Interface/NonInventory.lean (D611b): the model's A64 decode roots outside
# the form inventory. Runs the vendored inventory generators (tools/decode/inventory, from the IsaWitness pin
# c7ccafc, changed only to accept the model's `noncomputable def`) in a scratch root over model/, then retargets
# the output (module path, imports) and wraps it to C6. Exits 1 unless the raw output is the pinned table and
# Base.Interface.Form's rowOf matches the inventory.
set -e
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../../.." && pwd)
OUT=${RW_GEN_OUT:-$repo}   # output root; inputs (model/, pinned text) are read from the repo
mkdir -p "$OUT/IsaWitness/ModelIface/Decode/Interface"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/tools" "$tmp/IsaWitness/Std/Base/Inventory" "$tmp/IsaWitness/Std/Cycle"
cp "$here"/gen_inventory.py "$here"/gen_noninventory.py "$here"/ledger.py "$here"/instruction-inventory.json \
   "$here"/inventory-additions.tsv "$tmp/tools/"
cp "$here/../module_header.py" "$tmp/tools/"
ln -s "$repo/model" "$tmp/.model"; ln -s "$repo/model" "$tmp/model"
(cd "$tmp/tools" && python3 -B gen_inventory.py .. > /dev/null)        # writes the scratch Inventory/Defs.lean
python3 -B "$tmp/tools/gen_noninventory.py" "$tmp" > /dev/null
# Fidelity: the raw generator output must be the pinned table (PINNED.txt row 35) byte for byte, else stop.
pinned="$repo/docs/statements/pinned/IsaWitness/Std/Cycle/NonInventory.lean.txt"
if ! cmp -s "$tmp/IsaWitness/Std/Cycle/NonInventory.lean" "$pinned"; then
  echo "noninventory.sh: generated table differs from the pinned $pinned" >&2; exit 1
fi
# One inventory: Base's row table (Form.rowOf) must equal the inventory generator's fields, else stop.
python3 -B "$here/check_rows.py" "$repo/IsaWitness/Base/Interface/Form.lean" \
  "$tmp/IsaWitness/Std/Base/Inventory/Defs.lean" > /dev/null
python3 -B "$here/retarget.py" "$tmp/IsaWitness/Std/Cycle/NonInventory.lean" \
  "$OUT/IsaWitness/ModelIface/Decode/Interface/NonInventory.lean"
python3 -B "$here/../c6wrap.py" "$OUT/IsaWitness/ModelIface/Decode/Interface/NonInventory.lean"
