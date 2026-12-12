#!/bin/bash
# Build the Isla source tree for the evidence IR: rems-project/sail-arm 7d0581642d0e3aaca367bbc5650aca7c53057543
# arm-v9.4-a, with the model's committed Sail inputs laid over src/ (the same text the Lean model is generated from).
# Lean-only inputs are not used by Isla: 07-sharedisa_lean_extra, 22-termination_measures, 25-sharedisa_lean_splice
# (Isla uses its own splices/ for the same hooks). 23/24 are passed as ordinary files, 26-31 as -splice files.
# Usage: prep-overlay.sh SAIL_ARM_CHECKOUT MODEL_SOURCES WORK
#   MODEL_SOURCES = <repo>/model/sources: inputs/sail-inputs with patches/series applied (patch -p0, as its README),
#   or an already-patched sail-inputs directory.
set -eu
ARM=$1; MS=$2; W=$(mkdir -p "$3" && cd "$3" && pwd)
test "$(git -C "$ARM" rev-parse HEAD)" = 7d0581642d0e3aaca367bbc5650aca7c53057543
rm -rf "$W/arm" "$W/in" "$W/inputs"; mkdir -p "$W/in"; cp -r "$ARM/arm-v9.4-a" "$W/arm"
if [ -f "$MS/patches/series" ]; then
  cp -r "$MS/inputs" "$W/inputs"
  (cd "$W/inputs" && for p in $(grep -v "^#" "$MS/patches/series"); do patch -s -p0 < "$MS/patches/$p"; done)
  IN=$W/inputs/sail-inputs
else IN=$MS; fi
for f in 00:prelude 01:decode_start 02:builtins 03:v8_base 04:stubs 05:interrupts 06:interface 08:devices 09:impdefs \
         10:mem 11:sysregs_autogen 12:sysregs 13:reset 14:instrs32 15:instrs64 16:instrs64_sve 17:instrs64_sme \
         18:decode_end 19:fetch 20:map_clauses 21:event_clauses; do
  cp "$IN/${f%%:*}-${f#*:}.sail" "$W/arm/src/${f#*:}.sail"
done
cp "$IN/23-armcert-c40-config.sail" "$W/in/ordinary-1.ordinary.sail"
cp "$IN/24-armcert-c47-config.sail" "$W/in/ordinary-2.ordinary.sail"
cp "$IN/26-armcert_c27.sail" "$W/in/armcert_c27.sail"
n=1; for f in 27-armcert_c27b 28-armcert_s27 29-armcert-c27c 30-armcert-c47 31-armcert-c47-impdef; do cp "$IN/$f.sail" "$W/in/addendum-$n.sail"; n=$((n+1)); done
cp "$(dirname "$0")"/splices/*.sail "$W/in/"
(cd "$IN" && sha256sum [0-3][0-9]-*.sail) > "$W/INPUTS.sha256"
M=$(dirname "$0")/../../../evidence/isla-tier2/R3E-INPUTS.sha256
[ -f "$M" ] && { diff -q "$W/INPUTS.sha256" "$M" > /dev/null && echo "inputs = R3E-INPUTS.sha256" || echo "inputs DIFFER from R3E-INPUTS.sha256 (expected for a new model version)"; }
