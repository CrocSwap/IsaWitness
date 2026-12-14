#!/bin/sh
# Regenerate the generated part of IsaWitness.ModelIface.Decode (D614): SIMD and LdSt decoder segment route tables
# and their exactness proofs, the C7 Interface/private split, and DecodeFacts + its Export instance.
# Inputs are read from the repository (model/ and Decode's hand-written modules). Outputs go under
# ${RW_GEN_OUT:-<repository root>}. With RW_GEN_OUT set, only the hand-written Decode modules are copied there
# first (never a generated one); then every generated file is written fresh.
set -e
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../.." && pwd)
OUT=${RW_GEN_OUT:-$repo}; export DECODE_OUT="$OUT"
D="$OUT/IsaWitness/ModelIface/Decode"
if [ "$OUT" != "$repo" ]; then
  python3 -B "$here/seed_hand.py" "$repo" "$OUT" "sh tools/decode/generate.sh"
fi
mkdir -p "$D/SimdSegments" "$D/LdstSegments"
cd "$here"
python3 -B gen_simd_routes.py
python3 -B gen_ldst_routes.py
python3 -B c6wrap.py "$D/SimdSegments.lean" "$D"/SimdSegments/*.lean "$D/LdstSegments.lean" "$D"/LdstSegments/*.lean
# C7: definitions and rfl facts to Interface/ (foundational), proofs stay private
python3 -B fsplit.py "$D" $(cd "$D" && ls SimdSegments/S*.lean LdstSegments/S*.lean | sed 's/\.lean$//') SimdSegments LdstSegments
python3 -B c6wrap.py "$D/SimdSegments.lean" "$D/LdstSegments.lean" "$D/Internal/SimdSegments.lean" "$D/Internal/LdstSegments.lean"
# DecodeFacts (foundational statements) and its [X] instance
python3 -B gen_facts.py
python3 -B c6wrap.py "$D/Interface/Facts.lean" "$D/Export.lean"
