#!/bin/bash
# Generate the Isla IR from a prep-overlay.sh work dir (gen-ir-original.sh from isla-arm 84d960b, paths parametrized).
# Needs: SAIL_ACTIVATE (Sail 0.20.3 SDK activate script), ISLA_PLUGIN (sail_plugin_isla.cmxs built from Isla e9b5d945
# isla-sail with the patches in patches/). ~10 min, ~13.5 GB RSS: run detached (D456: nice 19, MemoryMax slice).
# Usage: gen-ir.sh WORK
set -eu
W=$(cd "$1" && pwd); OUT=$W/out/a; I=$W/in
source "${SAIL_ACTIVATE:?}"
mkdir -p "$W/empty-plugins" "$W/out"; export SAIL_PLUGIN_DIR=$W/empty-plugins
cd "$W/arm"
SRCS="src/decode_start.sail src/builtins.sail src/v8_base.sail src/stubs.sail src/interrupts.sail src/interface.sail src/devices.sail src/impdefs.sail src/mem.sail src/sysregs_autogen.sail src/sysregs.sail src/reset.sail src/instrs32.sail src/instrs64.sail src/instrs64_sve.sail src/instrs64_sme.sail src/decode_end.sail src/fetch.sail src/map_clauses.sail src/event_clauses.sail"
SPLICE="-splice src/isla_splice.sail"
for s in sharedisa_isla_splice armcert_c27 addendum-1 addendum-2 addendum-3 addendum-4 addendum-5; do SPLICE="$SPLICE -splice $I/$s.sail"; done
echo "plugin $(sha256sum "${ISLA_PLUGIN:?}")"; date -u +%FT%TZ
sail --memo-z3-path "$OUT.smt-cache" -plugin "$ISLA_PLUGIN" -isla -verbose 1 -mono_rewrites src/prelude.sail \
  "$I/sharedisa_isla_regs.sail" $SRCS src/elfmain.sail src/isla_main.sail "$I/ordinary-1.ordinary.sail" "$I/ordinary-2.ordinary.sail" \
  $SPLICE -o "$OUT"
date -u +%FT%TZ; sha256sum "$OUT.ir"
