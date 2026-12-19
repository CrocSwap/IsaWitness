#!/bin/sh
# The witness generator has no outputs in this library. A returning
# synthetic witness must bring its inputs and byte-for-byte replay.
set -eu
cd "$(dirname "$0")/../.."
for path in tools/witgen/specs IsaWitness/Release/Export/D2049/*.lean IsaWitness/Release/Export/Syn*.lean; do
  if [ -e "$path" ]; then
    echo "STALE $path has no registered generator"
    exit 1
  fi
done
