#!/bin/sh
# tools/base/generate.sh [ROOT] (l4-fidelity): regenerate IsaWitness/Base/Interface/{Form,Classify}.lean and
# IsaWitness/Base/AllFormsCheck.lean. Outputs go to $RW_GEN_OUT/<path> when set (C11 land check), else into ROOT.
# Inputs are only texts in the tree: the pinned v10 Inventory/Defs (sha256 checked against docs/statements/PINNED.txt)
# and the signed texts in docs/statements. Exit 1 if the pinned input does not verify or a generator assertion fails.
set -e
R=${1:-.}; S=$R/docs/statements; T=$(cd "$(dirname "$0")" && pwd)
W=${RW_GEN_OUT:-$R}; mkdir -p "$W/IsaWitness/Base/Interface"
INV=pinned/IsaWitness/Std/Base/Inventory/Defs.lean.txt
(cd "$S" && grep ' IsaWitness/Std/Base/Inventory/Defs.lean' PINNED.txt | awk '{print $1 "  pinned/" $3 ".txt"}' \
  | sha256sum -c --quiet)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 "$T/gen_form_rows.py" "$S/$INV" "$tmp/FormRowsM.lean" "$tmp/eq.lean" --match >/dev/null
python3 "$T/gen_base_form.py" "$S/$INV" "$tmp/FormRowsM.lean" "$W/IsaWitness/Base/Interface/Form.lean" >/dev/null
python3 "$T/gen_base_classify.py" "$S" "$W/IsaWitness/Base/Interface/Classify.lean" literal \
  "$W/IsaWitness/Base/Interface/Form.lean" "$W/IsaWitness/Base/AllFormsCheck.lean" >/dev/null
echo "generate.sh: Base.Form and Base.Classify regenerated from pinned/signed texts"
