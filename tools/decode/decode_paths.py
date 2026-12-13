"""Paths and header for the ModelIface.Decode generators (D614). Retargeted from gen/old-isawitness/stdlib/tools/gen_reg_data.py."""
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
# Outputs go under DECODE_OUT (generate.sh sets it from RW_GEN_OUT); inputs are read from the repo.
OUT = Path(os.environ.get("DECODE_OUT", ROOT))
STD = OUT / "IsaWitness/ModelIface"
MODEL = ROOT / "model/ArmFull/Fn/M1049.lean"
HEADER = """/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/"""
