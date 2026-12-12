#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the ADD/ADDS/SUB/SUBS (shifted register) form modules.

Parameters are read from the sources: pattern, mask and SEE index from Inventory.lean; the decode function is
checked to have no draw. The binding template below is the 64-bit ADD (shifted register) binding; each form's
fixed bits are substituted and every constant bit lemma is recomputed from them.
Usage: python3 tools/gen_addsub_shift.py <package root>
"""
import re, sys, pathlib

from module_header import module_source as lean_module_source

ROOT = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".")
STD = ROOT / "IsaWitness/Std"
OUT = STD / "Forms/AddSubShift"
HDR = "/-\nCopyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.\n-/\n"
SUFFIX = "_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg"
MNEMS = ["add", "adds", "sub", "subs"]

TEMPLATE = "def addShiftWord (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) : BitVec 32 := ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn) +++ Rd)\n\nprivate theorem addShiftBits_0_5 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 0 5 = Rd := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 0 5 = (Rd).extractLsb' 0 5 :=\n      BitVec.extractLsb'_append_eq_of_add_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_5_5 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 5 5 = Rn := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 5 5 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 0 5 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 0 5 = (Rn).extractLsb' 0 5 :=\n      BitVec.extractLsb'_append_eq_of_add_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_10_6 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 10 6 = imm6 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 10 6 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 5 6 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 5 6 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 0 6 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 0 6 = (imm6).extractLsb' 0 6 :=\n      BitVec.extractLsb'_append_eq_of_add_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_16_5 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 16 5 = Rm := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 16 5 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 11 5 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 11 5 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 6 5 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 6 5 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 0 5 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 0 5 = (Rm).extractLsb' 0 5 :=\n      BitVec.extractLsb'_append_eq_of_add_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_21_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 21 1 = 0#1 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 21 1 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 16 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 16 1 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 11 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 11 1 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 5 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 5 1 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 0 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 0 1 = (0#1).extractLsb' 0 1 :=\n      BitVec.extractLsb'_append_eq_of_add_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_22_2 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 22 2 = shift := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 22 2 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 17 2 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 17 2 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 12 2 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 12 2 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 6 2 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 6 2 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 1 2 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 1 2 = ((139#8 +++ shift)).extractLsb' 0 2 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 0 2 = (shift).extractLsb' 0 2 :=\n      BitVec.extractLsb'_append_eq_of_add_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_24_7 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 24 7 = 11#7 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 24 7 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 19 7 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 19 7 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 14 7 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 14 7 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 8 7 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 8 7 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 3 7 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 3 7 = ((139#8 +++ shift)).extractLsb' 2 7 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 2 7 = (139#8).extractLsb' 0 7 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_25_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 25 1 = 1#1 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 25 1 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 20 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 20 1 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 15 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 15 1 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 9 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 9 1 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 4 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 4 1 = ((139#8 +++ shift)).extractLsb' 3 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 3 1 = (139#8).extractLsb' 1 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_25_3 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 25 3 = 5#3 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 25 3 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 20 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 20 3 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 15 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 15 3 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 9 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 9 3 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 4 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 4 3 = ((139#8 +++ shift)).extractLsb' 3 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 3 3 = (139#8).extractLsb' 1 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_25_4 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 25 4 = 5#4 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 25 4 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 20 4 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 20 4 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 15 4 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 15 4 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 9 4 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 9 4 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 4 4 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 4 4 = ((139#8 +++ shift)).extractLsb' 3 4 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 3 4 = (139#8).extractLsb' 1 4 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_26_3 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 26 3 = 2#3 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 26 3 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 21 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 21 3 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 16 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 16 3 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 10 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 10 3 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 5 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 5 3 = ((139#8 +++ shift)).extractLsb' 4 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 4 3 = (139#8).extractLsb' 2 3 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_27_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 27 1 = 1#1 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 27 1 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 22 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 22 1 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 17 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 17 1 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 11 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 11 1 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 6 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 6 1 = ((139#8 +++ shift)).extractLsb' 5 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 5 1 = (139#8).extractLsb' 3 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_29_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 29 1 = 0#1 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 29 1 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 24 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 24 1 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 19 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 19 1 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 13 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 13 1 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 8 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 8 1 = ((139#8 +++ shift)).extractLsb' 7 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 7 1 = (139#8).extractLsb' 5 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_30_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 30 1 = 0#1 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 30 1 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 25 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 25 1 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 20 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 20 1 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 14 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 14 1 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 9 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 9 1 = ((139#8 +++ shift)).extractLsb' 8 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 8 1 = (139#8).extractLsb' 6 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftBits_31_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    (addShiftWord Rd Rn imm6 Rm shift).extractLsb' 31 1 = 1#1 := by\n  calc\n    ((addShiftWord Rd Rn imm6 Rm shift)).extractLsb' 31 1 = ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 26 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)) (xlo := Rd) (by decide)\n    ((((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6) +++ Rn)).extractLsb' 26 1 = (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 21 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)) (xlo := Rn) (by decide)\n    (((((139#8 +++ shift) +++ 0#1) +++ Rm) +++ imm6)).extractLsb' 21 1 = ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 15 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (((139#8 +++ shift) +++ 0#1) +++ Rm)) (xlo := imm6) (by decide)\n    ((((139#8 +++ shift) +++ 0#1) +++ Rm)).extractLsb' 15 1 = (((139#8 +++ shift) +++ 0#1)).extractLsb' 10 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := ((139#8 +++ shift) +++ 0#1)) (xlo := Rm) (by decide)\n    (((139#8 +++ shift) +++ 0#1)).extractLsb' 10 1 = ((139#8 +++ shift)).extractLsb' 9 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := (139#8 +++ shift)) (xlo := 0#1) (by decide)\n    ((139#8 +++ shift)).extractLsb' 9 1 = (139#8).extractLsb' 7 1 :=\n      BitVec.extractLsb'_append_eq_of_le (xhi := 139#8) (xlo := shift) (by decide)\n    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self\nprivate theorem addShiftReject_10_21_1486856 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    ((addShiftWord Rd Rn imm6 Rm shift).extractLsb' 10 21 == 1486856#21) = false := by\n  apply rejectSlice (addShiftWord Rd Rn imm6 Rm shift) (hi := 30) (lo := 10) (bit := 30)\n    _ (by decide) (by decide)\n  unfold addShiftWord\n  simp (config := {decide := true}) only [BitVec.getLsbD_append, Nat.reduceSub, ite_true, ite_false] <;> decide\nprivate theorem addShiftReject_21_10_208 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    ((addShiftWord Rd Rn imm6 Rm shift).extractLsb' 21 10 == 208#10) = false := by\n  apply rejectSlice (addShiftWord Rd Rn imm6 Rm shift) (hi := 30) (lo := 21) (bit := 28)\n    _ (by decide) (by decide)\n  unfold addShiftWord\n  simp (config := {decide := true}) only [BitVec.getLsbD_append, Nat.reduceSub, ite_true, ite_false] <;> decide\nprivate theorem addShiftReject_21_10_464 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    ((addShiftWord Rd Rn imm6 Rm shift).extractLsb' 21 10 == 464#10) = false := by\n  apply rejectSlice (addShiftWord Rd Rn imm6 Rm shift) (hi := 30) (lo := 21) (bit := 29)\n    _ (by decide) (by decide)\n  unfold addShiftWord\n  simp (config := {decide := true}) only [BitVec.getLsbD_append, Nat.reduceSub, ite_true, ite_false] <;> decide\nprivate theorem addShiftReject_21_10_720 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    ((addShiftWord Rd Rn imm6 Rm shift).extractLsb' 21 10 == 720#10) = false := by\n  apply rejectSlice (addShiftWord Rd Rn imm6 Rm shift) (hi := 30) (lo := 21) (bit := 30)\n    _ (by decide) (by decide)\n  unfold addShiftWord\n  simp (config := {decide := true}) only [BitVec.getLsbD_append, Nat.reduceSub, ite_true, ite_false] <;> decide\nprivate theorem addShiftReject_21_10_976 (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2) :\n    ((addShiftWord Rd Rn imm6 Rm shift).extractLsb' 21 10 == 976#10) = false := by\n  apply rejectSlice (addShiftWord Rd Rn imm6 Rm shift) (hi := 30) (lo := 21) (bit := 30)\n    _ (by decide) (by decide)\n  unfold addShiftWord\n  simp (config := {decide := true}) only [BitVec.getLsbD_append, Nat.reduceSub, ite_true, ite_false] <;> decide\ntheorem addShiftBinding (word : BitVec 32) (Rd : BitVec 5) (Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (shift : BitVec 2)\n    (encoding : word = (addShiftWord Rd Rn imm6 Rm shift)) : Binding word 14 (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm shift 0#1 0#1 1#1) := by\n  subst word\n  constructor\n  intro real realInstance pc s ready\n  rw [ArmFull.Functions.__DecodeA64]\n  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.slice, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, pure_bind, beq_self_eq_true, BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, addShiftBits_25_1 Rd Rn imm6 Rm shift, addShiftBits_25_3 Rd Rn imm6 Rm shift, addShiftBits_25_4 Rd Rn imm6 Rm shift, addShiftBits_26_3 Rd Rn imm6 Rm shift, addShiftBits_27_1 Rd Rn imm6 Rm shift, addShiftBits_31_1 Rd Rn imm6 Rm shift]\n  rw [ArmFull.Functions.__DecodeA64_DataProcReg]\n  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.slice, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, pure_bind, beq_self_eq_true, BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, addShiftReject_10_21_1486856 Rd Rn imm6 Rm shift, addShiftReject_21_10_208 Rd Rn imm6 Rm shift, addShiftReject_21_10_464 Rd Rn imm6 Rm shift, addShiftReject_21_10_720 Rd Rn imm6 Rm shift, addShiftReject_21_10_976 Rd Rn imm6 Rm shift, addShiftBits_21_1 Rd Rn imm6 Rm shift, addShiftBits_24_7 Rd Rn imm6 Rm shift]\n  show EStateM.bind _ _ s = _\n  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, PreSail.writeReg_apply, ready, ite_true] <;>\n    simp only [BitVec.slice, addShiftBits_0_5 Rd Rn imm6 Rm shift, addShiftBits_5_5 Rd Rn imm6 Rm shift, addShiftBits_10_6 Rd Rn imm6 Rm shift, addShiftBits_16_5 Rd Rn imm6 Rm shift, addShiftBits_22_2 Rd Rn imm6 Rm shift, addShiftBits_29_1 Rd Rn imm6 Rm shift, addShiftBits_30_1 Rd Rn imm6 Rm shift, addShiftBits_31_1 Rd Rn imm6 Rm shift] <;> rfl\n#print axioms addShiftBinding\n"

inv = (STD / "Inventory.lean").read_text()

def inv_get(fn, form):
    m = re.search(r"def Form\.%s\b.*?\n(.*?)\n\n" % fn, inv, re.S)
    m2 = re.search(r"\| \.«%s» => (.+)" % re.escape(form), m.group(1))
    return m2.group(1).strip()

def model_def(name):
    for p in (ROOT / ".model/ArmFull").rglob("*.lean"):
        t = p.read_text()
        i = t.find("def %s " % name)
        if i >= 0:
            return t[i:t.find("\n\n\n", i)]
    raise SystemExit("not found: " + name)

def binding(m, width, c8, S, op, see):
    fixed = c8 << 24          # bits 31..24; bit 21 is 0
    C = m.capitalize()
    t = TEMPLATE
    t = t.replace("139#8", "%d#8" % c8)
    def fix(mo):
        lo, n = int(mo.group(1)), int(mo.group(2))
        assert all(b == 21 or b >= 24 for b in range(lo, lo + n)), mo.group(0)
        return ".extractLsb' %d %d = %d#%d" % (lo, n, (fixed >> lo) & ((1 << n) - 1), n)
    t = re.sub(r"\.extractLsb' (\d+) (\d+) = (\d+)#(\d+)", fix, t)
    # reject lemmas: re-pick the witness bit, a fixed bit where this word and the clause constant differ
    fixed_pos = [21] + list(range(24, 32))
    def fixrej(mo):
        lo, n, val = int(mo.group(1)), int(mo.group(2)), int(mo.group(3))
        block = mo.group(0)
        cands = [b for b in fixed_pos if lo <= b < lo + n and ((fixed >> b) & 1) != ((val >> (b - lo)) & 1)]
        assert cands, ("clause not rejectable on fixed bits", m, width, lo, n, val)
        return re.sub(r"\(bit := \d+\)", "(bit := %d)" % cands[0], block)
    t = re.sub(r"Reject_(\d+)_(\d+)_(\d+) .*?<;> decide", fixrej, t, flags=re.S)
    t = t.replace("addShiftWord", "wordOf").replace("addShiftBits_", "bits_").replace("addShiftBinding", "binding")
    t = t.replace("decode_add" + SUFFIX, "decode_" + m + SUFFIX)
    t = t.replace("Binding word 14 (", "Binding word %d (" % see)
    t = t.replace("Rd Rn imm6 Rm shift 0#1 0#1 1#1)", "Rd Rn imm6 Rm shift %d#1 %d#1 %d#1)" % (S, op, 1 if width == 64 else 0))
    ns = "IsaWitness.Std.Forms.AddSubShift.%s.B%d" % (C, width)
    return (HDR + "import IsaWitness.Std.Decode.Binding\n\n/-! Exact dispatch of %s (shifted register), %d-bit, to its decode "
            "function. Generated by `tools/gen_addsub_shift.py`. -/\nopen Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions\n"
            "open IsaWitness.Std.Decode\nset_option maxHeartbeats 200000\nset_option maxRecDepth 2048\n"
            "set_option linter.unusedSimpArgs false\nnamespace %s\n\n" % (m.upper(), width, ns)) + t + "\nend %s\n" % ns

def form_module(m, form, mask, value, see, S, op):
    mid = (value >> 24) & 0x7F
    C = m.capitalize()
    Sb = "true" if S else "false"; opb = "true" if op else "false"
    dec = "decode_" + m + SUFFIX
    def decl(width, sfv):
        return f"""theorem dec{width} (x : Fields) (hs : x.sf = {sfv}#1) (s : State) :
    {dec} x.Rd x.Rn x.imm6 x.Rm x.shift {S}#1 {op}#1 {sfv}#1 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody {Sb} {opb} x) s := by
  delta {dec}
  rcases bit2_cases x.shift with h | h | h | h <;>
  simp (config := {{decide := true}}) only [h, hs, execBody, bad, BitVec.reduceBEq, Bool.true_or, Bool.false_or,
    Bool.false_and, Bool.true_and, Bool.or_false, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte,
    bind, EStateM.bind, decodeShift_run, decShift, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg,
    Int.toNat_natCast, Int.reduceLE, Int.reduceToNat, show (1#1 : BitVec 1) ≠ 0#1 by decide,
    show (0#1 : BitVec 1) ≠ 1#1 by decide] <;>
  first | rfl | (split <;> rfl)

theorem encode_eq{width} (x : Fields) (h : x.sf = {sfv}#1) :
    encode x = B{width}.wordOf x.Rd x.Rn x.imm6 x.Rm x.shift := by
  simp only [encode, encodeG, B{width}.wordOf, h]
  have : ({sfv}#1 +++ {mid}#7 : BitVec 8) = {(sfv << 7) | mid}#8 := by decide
  rw [this]

"""
    return HDR + f"""import IsaWitness.Std.Forms.AddSubShift.Core
import IsaWitness.Std.Forms.AddSubShift.{C}Binding64
import IsaWitness.Std.Forms.AddSubShift.{C}Binding32

/-!
# {m.upper()} (shifted register)

Generated by `tools/gen_addsub_shift.py`. Form `{form}`: pattern {mask:#010X} / {value:#010X}, SEE index {see}, no
decode draw, `S` = {S}, `op` = {op}. The proof is `Kit/BtiStep`'s, given this form's decode equation.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.AddSubImm
set_option autoImplicit false
namespace IsaWitness.Std.Forms.AddSubShift.{C}

abbrev form : Form := .«{form}»

def encode : Fields → BitVec 32 := encodeG {mid}#7

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encodeG {mid}#7 x &&& {mask:#010X}#32 = {value:#010X}#32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [encodeG, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {{decide := true}}))
  omega

theorem mid_of_mask (w : BitVec 32) (h : w &&& form.mask = form.value) : w.extractLsb' 24 7 = {mid}#7 := by
  replace h : w &&& {mask:#010X}#32 = {value:#010X}#32 := h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun v : BitVec 32 => v.getLsbD (24 + i)) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb'] at this ⊢
  iterate 7 (rcases i with _ | i; · simp_all (config := {{decide := true}}))
  omega

theorem bit21_of_mask (w : BitVec 32) (h : w &&& form.mask = form.value) : w.extractLsb' 21 1 = 0#1 := by
  replace h : w &&& {mask:#010X}#32 = {value:#010X}#32 := h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun v : BitVec 32 => v.getLsbD (21 + i)) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb'] at this ⊢
  iterate 1 (rcases i with _ | i; · simp_all (config := {{decide := true}}))
  omega

{decl(64, 1)}{decl(32, 0)}theorem decode_eq : BtiStep.DecodeEq encode (execBody {Sb} {opb}) form.seeIndex [] := by
  intro real _ x pc s ready
  replace ready : (Register.SEE.get s.regs <b {see}) = true := ready
  rcases bit1_cases x.sf with hs | hs
  · rw [encode_eq32 x hs, (B32.binding _ x.Rd x.Rn x.imm6 x.Rm x.shift rfl).dispatch real pc s ready]
    exact dec32 x hs _
  · rw [encode_eq64 x hs, (B64.binding _ x.Rd x.Rn x.imm6 x.Rm x.shift rfl).dispatch real pc s ready]
    exact dec64 x hs _

noncomputable def spec : FormSpec form :=
  BtiStep.spec (execSpec {Sb} {opb}) [] encode encode_mask (encodeG_inj _)
    (fun w h _ => encodeG_onto _ w (mid_of_mask w h) (bit21_of_mask w h)) (by decide) rfl

theorem step : StepTheorem spec := BtiStep.spec_step decode_eq (execSpec_eq {Sb} {opb})

#isaw_lint spec
#print axioms step

end IsaWitness.Std.Forms.AddSubShift.{C}
"""

def main():
    only = sys.argv[2:] or MNEMS
    made = []
    for m in only:
        form = m + SUFFIX
        mask = int(inv_get("mask", form).split("#")[0], 16)
        value = int(inv_get("value", form).split("#")[0], 16)
        see = int(inv_get("seeIndex", form))
        assert inv_get("seeFloor", form) == "none" and inv_get("reserved", form) == "[]", form
        assert "occLabel" not in model_def("decode_" + form), form
        assert mask == 0x7F200000 and (value >> 24) & 0x1F == 0b01011, form
        S = (value >> 29) & 1; op = (value >> 30) & 1
        mid = (value >> 24) & 0x7F
        C = m.capitalize()
        (OUT / f"{C}Binding64.lean").write_text(lean_module_source(binding(m, 64, 0x80 | mid, S, op, see)))
        (OUT / f"{C}Binding32.lean").write_text(lean_module_source(binding(m, 32, mid, S, op, see)))
        (OUT / f"{C}.lean").write_text(lean_module_source(form_module(m, form, mask, value, see, S, op)))
        made.append((m, see, S, op))
    for r in made:
        print("%s see=%d S=%d op=%d" % r)

main()
