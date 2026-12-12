#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

exec "$(dirname -- "${BASH_SOURCE[0]}")/run-chip-tool.sh" scripts/VheWitnessPremiseReport.lean
