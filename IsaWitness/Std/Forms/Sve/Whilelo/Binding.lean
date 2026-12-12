-- SPDX-License-Identifier: Apache-2.0
-- Generated from ArmFull decoder guards by lane-a3 D366/gen.py.
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Encode
import all IsaWitness.Std.Forms.Sve.Whilelo.Encode
import all IsaWitness.Std.Forms.Sve.Whilelo.Fields
public import IsaWitness.Std.Forms.Sve.Route

namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem pass0 (real : Type) [SailReal real] (x : Fields) (pc : Int) :
    ArmFull.Functions.__DecodeA64_SVE__seg0 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg1 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg2 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg3 pc (encode x) = pure true := by
  have slice_4_1 : (encode x).extractLsb' 4 1 = 0#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_10_1 : (encode x).extractLsb' 10 1 = 1#1 := by
    exact sliceOfMask (lo := 10) (len := 1) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 0#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_15_1 : (encode x).extractLsb' 15 1 = 0#1 := by
    exact sliceOfMask (lo := 15) (len := 1) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 1#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 37#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_10_6_0 : ((encode x).extractLsb' 10 6 == 0#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (0#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_1 : ((encode x).extractLsb' 10 6 == 1#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 11) (1#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_2 : ((encode x).extractLsb' 10 6 == 2#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (2#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_6 : ((encode x).extractLsb' 10 6 == 6#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (6#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_8 : ((encode x).extractLsb' 10 6 == 8#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (8#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_9 : ((encode x).extractLsb' 10 6 == 9#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 11) (9#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_10 : ((encode x).extractLsb' 10 6 == 10#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (10#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_16 : ((encode x).extractLsb' 10 6 == 16#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (16#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_32 : ((encode x).extractLsb' 10 6 == 32#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (32#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_33 : ((encode x).extractLsb' 10 6 == 33#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 11) (33#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_40 : ((encode x).extractLsb' 10 6 == 40#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (40#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_41 : ((encode x).extractLsb' 10 6 == 41#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 11) (41#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_44 : ((encode x).extractLsb' 10 6 == 44#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (44#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_57 : ((encode x).extractLsb' 10 6 == 57#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 11) (57#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_908 : ((encode x).extractLsb' 10 12 == 908#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 10) (908#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_972 : ((encode x).extractLsb' 10 12 == 972#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 10) (972#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_2094 : ((encode x).extractLsb' 10 12 == 2094#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 10) (2094#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_5_10 : ((encode x).extractLsb' 11 5 == 10#5) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 15) (bit := 11) (10#5)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_4 : ((encode x).extractLsb' 12 4 == 4#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 14) (4#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_6 : ((encode x).extractLsb' 12 4 == 6#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (6#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_10 : ((encode x).extractLsb' 12 4 == 10#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (10#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_4_5 : ((encode x).extractLsb' 13 4 == 5#4) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 16) (bit := 13) (5#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_1 : ((encode x).extractLsb' 13 9 == 1#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (1#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_4 : ((encode x).extractLsb' 13 9 == 4#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (4#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_5 : ((encode x).extractLsb' 13 9 == 5#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (5#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_12 : ((encode x).extractLsb' 13 9 == 12#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (12#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_13 : ((encode x).extractLsb' 13 9 == 13#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (13#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_20 : ((encode x).extractLsb' 13 9 == 20#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (20#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_21 : ((encode x).extractLsb' 13 9 == 21#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (21#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_28 : ((encode x).extractLsb' 13 9 == 28#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (28#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_29 : ((encode x).extractLsb' 13 9 == 29#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (29#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_33 : ((encode x).extractLsb' 13 9 == 33#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (33#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_36 : ((encode x).extractLsb' 13 9 == 36#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (36#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_37 : ((encode x).extractLsb' 13 9 == 37#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (37#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_41 : ((encode x).extractLsb' 13 9 == 41#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (41#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_44 : ((encode x).extractLsb' 13 9 == 44#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (44#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_49 : ((encode x).extractLsb' 13 9 == 49#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (49#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_52 : ((encode x).extractLsb' 13 9 == 52#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (52#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_53 : ((encode x).extractLsb' 13 9 == 53#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (53#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_57 : ((encode x).extractLsb' 13 9 == 57#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (57#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_60 : ((encode x).extractLsb' 13 9 == 60#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (60#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_61 : ((encode x).extractLsb' 13 9 == 61#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (61#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_68 : ((encode x).extractLsb' 13 9 == 68#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (68#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_76 : ((encode x).extractLsb' 13 9 == 76#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (76#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_84 : ((encode x).extractLsb' 13 9 == 84#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (84#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_100 : ((encode x).extractLsb' 13 9 == 100#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (100#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_101 : ((encode x).extractLsb' 13 9 == 101#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (101#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_108 : ((encode x).extractLsb' 13 9 == 108#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (108#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_109 : ((encode x).extractLsb' 13 9 == 109#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (109#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_129 : ((encode x).extractLsb' 13 9 == 129#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (129#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_132 : ((encode x).extractLsb' 13 9 == 132#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (132#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_133 : ((encode x).extractLsb' 13 9 == 133#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (133#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_137 : ((encode x).extractLsb' 13 9 == 137#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (137#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_145 : ((encode x).extractLsb' 13 9 == 145#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (145#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_153 : ((encode x).extractLsb' 13 9 == 153#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (153#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_164 : ((encode x).extractLsb' 13 9 == 164#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (164#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_165 : ((encode x).extractLsb' 13 9 == 165#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (165#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_172 : ((encode x).extractLsb' 13 9 == 172#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (172#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_173 : ((encode x).extractLsb' 13 9 == 173#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (173#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_180 : ((encode x).extractLsb' 13 9 == 180#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (180#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_181 : ((encode x).extractLsb' 13 9 == 181#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (181#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_188 : ((encode x).extractLsb' 13 9 == 188#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (188#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_189 : ((encode x).extractLsb' 13 9 == 189#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (189#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_193 : ((encode x).extractLsb' 13 9 == 193#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (193#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_196 : ((encode x).extractLsb' 13 9 == 196#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (196#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_204 : ((encode x).extractLsb' 13 9 == 204#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (204#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_212 : ((encode x).extractLsb' 13 9 == 212#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (212#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_220 : ((encode x).extractLsb' 13 9 == 220#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (220#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_228 : ((encode x).extractLsb' 13 9 == 228#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (228#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_236 : ((encode x).extractLsb' 13 9 == 236#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (236#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_244 : ((encode x).extractLsb' 13 9 == 244#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (244#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_252 : ((encode x).extractLsb' 13 9 == 252#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (252#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_326 : ((encode x).extractLsb' 13 9 == 326#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (326#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_334 : ((encode x).extractLsb' 13 9 == 334#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (334#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_342 : ((encode x).extractLsb' 13 9 == 342#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (342#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_350 : ((encode x).extractLsb' 13 9 == 350#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (350#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_390 : ((encode x).extractLsb' 13 9 == 390#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (390#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_204885 : ((encode x).extractLsb' 13 19 == 204885#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (204885#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_205893 : ((encode x).extractLsb' 13 19 == 205893#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (205893#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_205901 : ((encode x).extractLsb' 13 19 == 205901#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (205901#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_205909 : ((encode x).extractLsb' 13 19 == 205909#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (205909#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206421 : ((encode x).extractLsb' 13 19 == 206421#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206421#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206429 : ((encode x).extractLsb' 13 19 == 206429#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206429#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206852 : ((encode x).extractLsb' 13 19 == 206852#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206852#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206860 : ((encode x).extractLsb' 13 19 == 206860#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206860#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206868 : ((encode x).extractLsb' 13 19 == 206868#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206868#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206884 : ((encode x).extractLsb' 13 19 == 206884#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206884#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206892 : ((encode x).extractLsb' 13 19 == 206892#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206892#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206900 : ((encode x).extractLsb' 13 19 == 206900#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206900#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206908 : ((encode x).extractLsb' 13 19 == 206908#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206908#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206933 : ((encode x).extractLsb' 13 19 == 206933#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206933#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207509 : ((encode x).extractLsb' 13 19 == 207509#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207509#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207517 : ((encode x).extractLsb' 13 19 == 207517#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207517#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207525 : ((encode x).extractLsb' 13 19 == 207525#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207525#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207533 : ((encode x).extractLsb' 13 19 == 207533#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207533#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207541 : ((encode x).extractLsb' 13 19 == 207541#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207541#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207549 : ((encode x).extractLsb' 13 19 == 207549#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207549#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207573 : ((encode x).extractLsb' 13 19 == 207573#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207573#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207581 : ((encode x).extractLsb' 13 19 == 207581#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207581#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207589 : ((encode x).extractLsb' 13 19 == 207589#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207589#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207597 : ((encode x).extractLsb' 13 19 == 207597#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207597#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207605 : ((encode x).extractLsb' 13 19 == 207605#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207605#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207613 : ((encode x).extractLsb' 13 19 == 207613#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207613#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207941 : ((encode x).extractLsb' 13 19 == 207941#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207941#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207949 : ((encode x).extractLsb' 13 19 == 207949#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207949#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207957 : ((encode x).extractLsb' 13 19 == 207957#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (207957#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208037 : ((encode x).extractLsb' 13 19 == 208037#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208037#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208045 : ((encode x).extractLsb' 13 19 == 208045#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208045#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208101 : ((encode x).extractLsb' 13 19 == 208101#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208101#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208109 : ((encode x).extractLsb' 13 19 == 208109#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208109#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208453 : ((encode x).extractLsb' 13 19 == 208453#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208453#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208461 : ((encode x).extractLsb' 13 19 == 208461#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208461#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208469 : ((encode x).extractLsb' 13 19 == 208469#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208469#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208477 : ((encode x).extractLsb' 13 19 == 208477#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208477#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208517 : ((encode x).extractLsb' 13 19 == 208517#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208517#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208525 : ((encode x).extractLsb' 13 19 == 208525#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208525#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208549 : ((encode x).extractLsb' 13 19 == 208549#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208549#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208557 : ((encode x).extractLsb' 13 19 == 208557#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208557#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208565 : ((encode x).extractLsb' 13 19 == 208565#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208565#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208573 : ((encode x).extractLsb' 13 19 == 208573#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208573#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208581 : ((encode x).extractLsb' 13 19 == 208581#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208581#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208589 : ((encode x).extractLsb' 13 19 == 208589#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208589#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208613 : ((encode x).extractLsb' 13 19 == 208613#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208613#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208621 : ((encode x).extractLsb' 13 19 == 208621#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208621#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208629 : ((encode x).extractLsb' 13 19 == 208629#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208629#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208637 : ((encode x).extractLsb' 13 19 == 208637#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (208637#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_8_131 : ((encode x).extractLsb' 14 8 == 131#8) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 21) (bit := 14) (131#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_8_135 : ((encode x).extractLsb' 14 8 == 135#8) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 21) (bit := 14) (135#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_8_143 : ((encode x).extractLsb' 14 8 == 143#8) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 21) (bit := 14) (143#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_17_5_0 : ((encode x).extractLsb' 17 5 == 0#5) = false := by
    exact rejectMaskedSlice (lo := 17) (hi := 21) (bit := 21) (0#5)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_19_3_2 : ((encode x).extractLsb' 19 3 == 2#3) = false := by
    exact rejectMaskedSlice (lo := 19) (hi := 21) (bit := 21) (2#3)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_19_13_3235 : ((encode x).extractLsb' 19 13 == 3235#13) = false := by
    exact rejectMaskedSlice (lo := 19) (hi := 31) (bit := 21) (3235#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_33 : ((encode x).extractLsb' 21 11 == 33#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (33#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_35 : ((encode x).extractLsb' 21 11 == 35#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (35#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_801 : ((encode x).extractLsb' 21 11 == 801#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (801#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_803 : ((encode x).extractLsb' 21 11 == 803#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (803#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_805 : ((encode x).extractLsb' 21 11 == 805#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (805#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_807 : ((encode x).extractLsb' 21 11 == 807#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (807#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_808 : ((encode x).extractLsb' 21 11 == 808#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (808#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_809 : ((encode x).extractLsb' 21 11 == 809#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 30) (809#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_23_9_9 : ((encode x).extractLsb' 23 9 == 9#9) = false := by
    exact rejectMaskedSlice (lo := 23) (hi := 31) (bit := 24) (9#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_23_9_200 : ((encode x).extractLsb' 23 9 == 200#9) = false := by
    exact rejectMaskedSlice (lo := 23) (hi := 31) (bit := 24) (200#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg0, ArmFull.Functions.__DecodeA64_SVE__seg1, ArmFull.Functions.__DecodeA64_SVE__seg2, ArmFull.Functions.__DecodeA64_SVE__seg3,
    slice_4_1, slice_10_1, slice_13_3, slice_15_1,
    slice_21_1, slice_24_8, reject_10_6_0, reject_10_6_1,
    reject_10_6_2, reject_10_6_6, reject_10_6_8, reject_10_6_9,
    reject_10_6_10, reject_10_6_16, reject_10_6_32, reject_10_6_33,
    reject_10_6_40, reject_10_6_41, reject_10_6_44, reject_10_6_57,
    reject_10_12_908, reject_10_12_972, reject_10_12_2094, reject_11_5_10,
    reject_12_4_4, reject_12_4_6, reject_12_4_10, reject_13_4_5,
    reject_13_9_1, reject_13_9_4, reject_13_9_5, reject_13_9_12,
    reject_13_9_13, reject_13_9_20, reject_13_9_21, reject_13_9_28,
    reject_13_9_29, reject_13_9_33, reject_13_9_36, reject_13_9_37,
    reject_13_9_41, reject_13_9_44, reject_13_9_49, reject_13_9_52,
    reject_13_9_53, reject_13_9_57, reject_13_9_60, reject_13_9_61,
    reject_13_9_68, reject_13_9_76, reject_13_9_84, reject_13_9_100,
    reject_13_9_101, reject_13_9_108, reject_13_9_109, reject_13_9_129,
    reject_13_9_132, reject_13_9_133, reject_13_9_137, reject_13_9_145,
    reject_13_9_153, reject_13_9_164, reject_13_9_165, reject_13_9_172,
    reject_13_9_173, reject_13_9_180, reject_13_9_181, reject_13_9_188,
    reject_13_9_189, reject_13_9_193, reject_13_9_196, reject_13_9_204,
    reject_13_9_212, reject_13_9_220, reject_13_9_228, reject_13_9_236,
    reject_13_9_244, reject_13_9_252, reject_13_9_326, reject_13_9_334,
    reject_13_9_342, reject_13_9_350, reject_13_9_390, reject_13_19_204885,
    reject_13_19_205893, reject_13_19_205901, reject_13_19_205909, reject_13_19_206421,
    reject_13_19_206429, reject_13_19_206852, reject_13_19_206860, reject_13_19_206868,
    reject_13_19_206884, reject_13_19_206892, reject_13_19_206900, reject_13_19_206908,
    reject_13_19_206933, reject_13_19_207509, reject_13_19_207517, reject_13_19_207525,
    reject_13_19_207533, reject_13_19_207541, reject_13_19_207549, reject_13_19_207573,
    reject_13_19_207581, reject_13_19_207589, reject_13_19_207597, reject_13_19_207605,
    reject_13_19_207613, reject_13_19_207941, reject_13_19_207949, reject_13_19_207957,
    reject_13_19_208037, reject_13_19_208045, reject_13_19_208101, reject_13_19_208109,
    reject_13_19_208453, reject_13_19_208461, reject_13_19_208469, reject_13_19_208477,
    reject_13_19_208517, reject_13_19_208525, reject_13_19_208549, reject_13_19_208557,
    reject_13_19_208565, reject_13_19_208573, reject_13_19_208581, reject_13_19_208589,
    reject_13_19_208613, reject_13_19_208621, reject_13_19_208629, reject_13_19_208637,
    reject_14_8_131, reject_14_8_135, reject_14_8_143, reject_17_5_0,
    reject_19_3_2, reject_19_13_3235, reject_21_11_33, reject_21_11_35,
    reject_21_11_801, reject_21_11_803, reject_21_11_805, reject_21_11_807,
    reject_21_11_808, reject_21_11_809, reject_23_9_9, reject_23_9_200,
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
    Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    ↓reduceDIte, pure_bind, and_self, eq_self]

public theorem binding (x : Fields) :
    Binding (encode x) 1256 (decodeBody x) := by
  constructor
  intro real _ pc s ready
  rw [route real pc (encode x) (sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide))]
  have slice_4_1 : (encode x).extractLsb' 4 1 = 0#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_10_1 : (encode x).extractLsb' 10 1 = 1#1 := by
    exact sliceOfMask (lo := 10) (len := 1) (encode_mask x) (by decide)
  have slice_10_2 : (encode x).extractLsb' 10 2 = 3#2 := by
    exact sliceOfMask (lo := 10) (len := 2) (encode_mask x) (by decide)
  have slice_11_1 : (encode x).extractLsb' 11 1 = 1#1 := by
    exact sliceOfMask (lo := 11) (len := 1) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 0#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 1#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 37#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_10_6_0 : ((encode x).extractLsb' 10 6 == 0#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (0#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_1 : ((encode x).extractLsb' 10 6 == 1#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 11) (1#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_12 : ((encode x).extractLsb' 10 6 == 12#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 10) (12#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_0 : ((encode x).extractLsb' 13 9 == 0#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (0#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_8 : ((encode x).extractLsb' 13 9 == 8#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (8#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_24 : ((encode x).extractLsb' 13 9 == 24#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (24#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_64 : ((encode x).extractLsb' 13 9 == 64#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (64#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_72 : ((encode x).extractLsb' 13 9 == 72#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (72#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_80 : ((encode x).extractLsb' 13 9 == 80#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (80#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_88 : ((encode x).extractLsb' 13 9 == 88#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (88#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_96 : ((encode x).extractLsb' 13 9 == 96#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (96#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_104 : ((encode x).extractLsb' 13 9 == 104#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (104#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_128 : ((encode x).extractLsb' 13 9 == 128#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (128#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_132 : ((encode x).extractLsb' 13 9 == 132#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (132#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_140 : ((encode x).extractLsb' 13 9 == 140#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (140#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_144 : ((encode x).extractLsb' 13 9 == 144#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (144#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_152 : ((encode x).extractLsb' 13 9 == 152#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (152#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_156 : ((encode x).extractLsb' 13 9 == 156#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (156#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_160 : ((encode x).extractLsb' 13 9 == 160#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (160#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_164 : ((encode x).extractLsb' 13 9 == 164#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (164#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_168 : ((encode x).extractLsb' 13 9 == 168#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (168#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_172 : ((encode x).extractLsb' 13 9 == 172#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (172#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_176 : ((encode x).extractLsb' 13 9 == 176#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (176#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_184 : ((encode x).extractLsb' 13 9 == 184#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (184#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_188 : ((encode x).extractLsb' 13 9 == 188#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 15) (188#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_192 : ((encode x).extractLsb' 13 9 == 192#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (192#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_200 : ((encode x).extractLsb' 13 9 == 200#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (200#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_208 : ((encode x).extractLsb' 13 9 == 208#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (208#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_216 : ((encode x).extractLsb' 13 9 == 216#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 21) (216#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_33 : ((encode x).extractLsb' 21 11 == 33#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (33#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_35 : ((encode x).extractLsb' 21 11 == 35#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (35#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_37 : ((encode x).extractLsb' 21 11 == 37#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (37#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_39 : ((encode x).extractLsb' 21 11 == 39#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (39#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  rw [ArmFull.Functions.__DecodeA64_SVE]
  simp (config := {decide := true}) only [
    pass0 real x pc, ArmFull.Functions.__DecodeA64_SVE__seg4, decodeBody, slice_4_1,
    slice_10_1, slice_10_2, slice_11_1, slice_13_3,
    slice_21_1, slice_24_8, reject_10_6_0, reject_10_6_1,
    reject_10_6_12, reject_13_9_0, reject_13_9_8, reject_13_9_24,
    reject_13_9_64, reject_13_9_72, reject_13_9_80, reject_13_9_88,
    reject_13_9_96, reject_13_9_104, reject_13_9_128, reject_13_9_132,
    reject_13_9_140, reject_13_9_144, reject_13_9_152, reject_13_9_156,
    reject_13_9_160, reject_13_9_164, reject_13_9_168, reject_13_9_172,
    reject_13_9_176, reject_13_9_184, reject_13_9_188, reject_13_9_192,
    reject_13_9_200, reject_13_9_208, reject_13_9_216, reject_21_11_33,
    reject_21_11_35, reject_21_11_37, reject_21_11_39, field_size,
    field_rm, field_sf, field_rn, field_pd,
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
    Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    ↓reduceDIte, pure_bind, pure, EStateM.pure,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply,
    ready]
  all_goals first | rfl | cases decode_WHILELO_P_P_RR__ x.size x.rm x.sf 1#1 1#1 x.rn 0#1 x.pd _ <;> rfl

end IsaWitness.Std.Forms.Sve.Whilelo
