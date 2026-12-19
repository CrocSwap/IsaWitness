#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Reproduce the GB10 Linux EL0 ID-register observation, without updating the reference.
set -euo pipefail
cd "$(dirname "$0")/../../.."
out=.lake/host/gb10
mkdir -p "$out"
work=$(mktemp -d "$out/tmp.XXXXXXXX")
trap 'rm -f "$work/probe" "$work/id-registers.tsv"; rmdir "$work"' EXIT
cc -O2 -Wall -Wextra -Werror inputs/gb10/capture/probe_gb10_id_registers.c -o "$work/probe"
timeout 10 "$work/probe" >"$work/id-registers.tsv"
(cd "$work"; sha256sum -c ../../../../inputs/gb10/capture/expected.sha256)
mv -T "$work/id-registers.tsv" "$out/id-registers.tsv"
