-- SPDX-License-Identifier: Apache-2.0
-- Generated from ArmFull decoder guards by lane-a3 D366/gen.py.
module
public import IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
public import IsaWitness.Std.Forms.Sve.Route

namespace IsaWitness.Std.Forms.Sve.St1bBi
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
    ArmFull.Functions.__DecodeA64_SVE__seg3 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg4 pc (encode x) = pure true := by
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_15_1 : (encode x).extractLsb' 15 1 = 1#1 := by
    exact sliceOfMask (lo := 15) (len := 1) (encode_mask x) (by decide)
  have slice_23_9 : (encode x).extractLsb' 23 9 = 456#9 := by
    exact sliceOfMask (lo := 23) (len := 9) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 228#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_10_6_0 : ((encode x).extractLsb' 10 6 == 0#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (0#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_1 : ((encode x).extractLsb' 10 6 == 1#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (1#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_2 : ((encode x).extractLsb' 10 6 == 2#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (2#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_3 : ((encode x).extractLsb' 10 6 == 3#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (3#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_6 : ((encode x).extractLsb' 10 6 == 6#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (6#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_7 : ((encode x).extractLsb' 10 6 == 7#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (7#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_8 : ((encode x).extractLsb' 10 6 == 8#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (8#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_9 : ((encode x).extractLsb' 10 6 == 9#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (9#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_10 : ((encode x).extractLsb' 10 6 == 10#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (10#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_12 : ((encode x).extractLsb' 10 6 == 12#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (12#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_16 : ((encode x).extractLsb' 10 6 == 16#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (16#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_32 : ((encode x).extractLsb' 10 6 == 32#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (32#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_33 : ((encode x).extractLsb' 10 6 == 33#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (33#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_40 : ((encode x).extractLsb' 10 6 == 40#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (40#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_41 : ((encode x).extractLsb' 10 6 == 41#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (41#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_44 : ((encode x).extractLsb' 10 6 == 44#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (44#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_908 : ((encode x).extractLsb' 10 12 == 908#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (908#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_972 : ((encode x).extractLsb' 10 12 == 972#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (972#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_2094 : ((encode x).extractLsb' 10 12 == 2094#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (2094#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_5_10 : ((encode x).extractLsb' 11 5 == 10#5) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 15) (bit := 13) (10#5)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_1 : ((encode x).extractLsb' 12 4 == 1#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (1#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_4 : ((encode x).extractLsb' 12 4 == 4#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (4#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_6 : ((encode x).extractLsb' 12 4 == 6#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 15) (6#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_10 : ((encode x).extractLsb' 12 4 == 10#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 14) (10#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_4_5 : ((encode x).extractLsb' 13 4 == 5#4) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 16) (bit := 14) (5#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_0 : ((encode x).extractLsb' 13 9 == 0#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (0#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_1 : ((encode x).extractLsb' 13 9 == 1#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (1#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_4 : ((encode x).extractLsb' 13 9 == 4#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (4#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_5 : ((encode x).extractLsb' 13 9 == 5#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (5#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_8 : ((encode x).extractLsb' 13 9 == 8#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (8#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_12 : ((encode x).extractLsb' 13 9 == 12#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (12#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_13 : ((encode x).extractLsb' 13 9 == 13#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (13#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_20 : ((encode x).extractLsb' 13 9 == 20#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (20#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_21 : ((encode x).extractLsb' 13 9 == 21#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (21#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_24 : ((encode x).extractLsb' 13 9 == 24#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (24#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_28 : ((encode x).extractLsb' 13 9 == 28#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (28#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_29 : ((encode x).extractLsb' 13 9 == 29#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (29#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_33 : ((encode x).extractLsb' 13 9 == 33#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (33#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_36 : ((encode x).extractLsb' 13 9 == 36#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (36#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_37 : ((encode x).extractLsb' 13 9 == 37#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (37#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_41 : ((encode x).extractLsb' 13 9 == 41#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (41#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_44 : ((encode x).extractLsb' 13 9 == 44#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (44#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_49 : ((encode x).extractLsb' 13 9 == 49#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (49#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_52 : ((encode x).extractLsb' 13 9 == 52#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (52#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_53 : ((encode x).extractLsb' 13 9 == 53#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (53#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_57 : ((encode x).extractLsb' 13 9 == 57#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (57#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_60 : ((encode x).extractLsb' 13 9 == 60#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (60#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_61 : ((encode x).extractLsb' 13 9 == 61#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (61#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_64 : ((encode x).extractLsb' 13 9 == 64#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (64#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_68 : ((encode x).extractLsb' 13 9 == 68#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (68#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_72 : ((encode x).extractLsb' 13 9 == 72#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (72#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_76 : ((encode x).extractLsb' 13 9 == 76#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (76#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_80 : ((encode x).extractLsb' 13 9 == 80#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (80#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_84 : ((encode x).extractLsb' 13 9 == 84#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (84#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_88 : ((encode x).extractLsb' 13 9 == 88#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (88#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_96 : ((encode x).extractLsb' 13 9 == 96#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (96#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_100 : ((encode x).extractLsb' 13 9 == 100#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (100#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_101 : ((encode x).extractLsb' 13 9 == 101#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (101#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_104 : ((encode x).extractLsb' 13 9 == 104#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (104#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_108 : ((encode x).extractLsb' 13 9 == 108#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (108#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_109 : ((encode x).extractLsb' 13 9 == 109#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (109#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_128 : ((encode x).extractLsb' 13 9 == 128#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (128#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_129 : ((encode x).extractLsb' 13 9 == 129#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (129#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_132 : ((encode x).extractLsb' 13 9 == 132#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (132#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_133 : ((encode x).extractLsb' 13 9 == 133#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (133#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_137 : ((encode x).extractLsb' 13 9 == 137#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (137#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_140 : ((encode x).extractLsb' 13 9 == 140#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (140#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_144 : ((encode x).extractLsb' 13 9 == 144#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (144#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_145 : ((encode x).extractLsb' 13 9 == 145#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (145#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_152 : ((encode x).extractLsb' 13 9 == 152#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (152#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_153 : ((encode x).extractLsb' 13 9 == 153#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (153#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_156 : ((encode x).extractLsb' 13 9 == 156#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (156#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_160 : ((encode x).extractLsb' 13 9 == 160#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (160#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_164 : ((encode x).extractLsb' 13 9 == 164#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (164#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_165 : ((encode x).extractLsb' 13 9 == 165#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (165#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_168 : ((encode x).extractLsb' 13 9 == 168#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (168#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_172 : ((encode x).extractLsb' 13 9 == 172#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (172#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_173 : ((encode x).extractLsb' 13 9 == 173#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (173#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_176 : ((encode x).extractLsb' 13 9 == 176#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (176#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_180 : ((encode x).extractLsb' 13 9 == 180#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (180#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_181 : ((encode x).extractLsb' 13 9 == 181#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (181#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_184 : ((encode x).extractLsb' 13 9 == 184#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (184#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_188 : ((encode x).extractLsb' 13 9 == 188#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (188#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_189 : ((encode x).extractLsb' 13 9 == 189#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (189#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_192 : ((encode x).extractLsb' 13 9 == 192#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (192#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_193 : ((encode x).extractLsb' 13 9 == 193#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (193#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_196 : ((encode x).extractLsb' 13 9 == 196#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (196#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_200 : ((encode x).extractLsb' 13 9 == 200#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (200#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_204 : ((encode x).extractLsb' 13 9 == 204#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (204#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_208 : ((encode x).extractLsb' 13 9 == 208#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (208#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_212 : ((encode x).extractLsb' 13 9 == 212#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (212#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_216 : ((encode x).extractLsb' 13 9 == 216#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (216#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_220 : ((encode x).extractLsb' 13 9 == 220#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (220#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_228 : ((encode x).extractLsb' 13 9 == 228#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (228#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_236 : ((encode x).extractLsb' 13 9 == 236#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (236#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_244 : ((encode x).extractLsb' 13 9 == 244#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (244#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_252 : ((encode x).extractLsb' 13 9 == 252#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (252#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_326 : ((encode x).extractLsb' 13 9 == 326#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (326#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_334 : ((encode x).extractLsb' 13 9 == 334#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (334#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_342 : ((encode x).extractLsb' 13 9 == 342#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (342#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_350 : ((encode x).extractLsb' 13 9 == 350#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (350#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_390 : ((encode x).extractLsb' 13 9 == 390#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (390#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_204885 : ((encode x).extractLsb' 13 19 == 204885#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (204885#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_205893 : ((encode x).extractLsb' 13 19 == 205893#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (205893#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_205901 : ((encode x).extractLsb' 13 19 == 205901#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (205901#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_205909 : ((encode x).extractLsb' 13 19 == 205909#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (205909#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206421 : ((encode x).extractLsb' 13 19 == 206421#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (206421#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206429 : ((encode x).extractLsb' 13 19 == 206429#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (206429#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206852 : ((encode x).extractLsb' 13 19 == 206852#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206852#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206860 : ((encode x).extractLsb' 13 19 == 206860#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206860#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206868 : ((encode x).extractLsb' 13 19 == 206868#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206868#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206884 : ((encode x).extractLsb' 13 19 == 206884#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206884#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206892 : ((encode x).extractLsb' 13 19 == 206892#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206892#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206900 : ((encode x).extractLsb' 13 19 == 206900#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206900#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206908 : ((encode x).extractLsb' 13 19 == 206908#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (206908#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206933 : ((encode x).extractLsb' 13 19 == 206933#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (206933#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207509 : ((encode x).extractLsb' 13 19 == 207509#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207509#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207517 : ((encode x).extractLsb' 13 19 == 207517#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207517#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207525 : ((encode x).extractLsb' 13 19 == 207525#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207525#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207533 : ((encode x).extractLsb' 13 19 == 207533#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207533#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207541 : ((encode x).extractLsb' 13 19 == 207541#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207541#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207549 : ((encode x).extractLsb' 13 19 == 207549#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207549#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207573 : ((encode x).extractLsb' 13 19 == 207573#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207573#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207581 : ((encode x).extractLsb' 13 19 == 207581#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207581#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207589 : ((encode x).extractLsb' 13 19 == 207589#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207589#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207597 : ((encode x).extractLsb' 13 19 == 207597#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207597#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207605 : ((encode x).extractLsb' 13 19 == 207605#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207605#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207613 : ((encode x).extractLsb' 13 19 == 207613#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207613#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207941 : ((encode x).extractLsb' 13 19 == 207941#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207941#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207949 : ((encode x).extractLsb' 13 19 == 207949#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207949#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207957 : ((encode x).extractLsb' 13 19 == 207957#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (207957#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208037 : ((encode x).extractLsb' 13 19 == 208037#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208037#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208045 : ((encode x).extractLsb' 13 19 == 208045#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208045#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208101 : ((encode x).extractLsb' 13 19 == 208101#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208101#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208109 : ((encode x).extractLsb' 13 19 == 208109#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208109#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208453 : ((encode x).extractLsb' 13 19 == 208453#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208453#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208461 : ((encode x).extractLsb' 13 19 == 208461#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208461#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208469 : ((encode x).extractLsb' 13 19 == 208469#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208469#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208477 : ((encode x).extractLsb' 13 19 == 208477#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208477#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208517 : ((encode x).extractLsb' 13 19 == 208517#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208517#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208525 : ((encode x).extractLsb' 13 19 == 208525#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208525#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208549 : ((encode x).extractLsb' 13 19 == 208549#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208549#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208557 : ((encode x).extractLsb' 13 19 == 208557#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208557#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208565 : ((encode x).extractLsb' 13 19 == 208565#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208565#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208573 : ((encode x).extractLsb' 13 19 == 208573#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208573#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208581 : ((encode x).extractLsb' 13 19 == 208581#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208581#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208589 : ((encode x).extractLsb' 13 19 == 208589#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208589#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208613 : ((encode x).extractLsb' 13 19 == 208613#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208613#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208621 : ((encode x).extractLsb' 13 19 == 208621#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208621#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208629 : ((encode x).extractLsb' 13 19 == 208629#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208629#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208637 : ((encode x).extractLsb' 13 19 == 208637#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 14) (208637#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_19_3_2 : ((encode x).extractLsb' 19 3 == 2#3) = false := by
    exact rejectMaskedSlice (lo := 19) (hi := 21) (bit := 20) (2#3)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_19_13_3235 : ((encode x).extractLsb' 19 13 == 3235#13) = false := by
    exact rejectMaskedSlice (lo := 19) (hi := 31) (bit := 20) (3235#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_33 : ((encode x).extractLsb' 21 11 == 33#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (33#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_35 : ((encode x).extractLsb' 21 11 == 35#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (35#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_37 : ((encode x).extractLsb' 21 11 == 37#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (37#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_39 : ((encode x).extractLsb' 21 11 == 39#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (39#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_801 : ((encode x).extractLsb' 21 11 == 801#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 31) (801#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_803 : ((encode x).extractLsb' 21 11 == 803#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 31) (803#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_805 : ((encode x).extractLsb' 21 11 == 805#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (805#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_807 : ((encode x).extractLsb' 21 11 == 807#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (807#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_808 : ((encode x).extractLsb' 21 11 == 808#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (808#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_809 : ((encode x).extractLsb' 21 11 == 809#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (809#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg0, ArmFull.Functions.__DecodeA64_SVE__seg1, ArmFull.Functions.__DecodeA64_SVE__seg2, ArmFull.Functions.__DecodeA64_SVE__seg3,
    ArmFull.Functions.__DecodeA64_SVE__seg4, slice_13_3, slice_15_1, slice_23_9,
    slice_24_8, reject_10_6_0, reject_10_6_1, reject_10_6_2,
    reject_10_6_3, reject_10_6_6, reject_10_6_7, reject_10_6_8,
    reject_10_6_9, reject_10_6_10, reject_10_6_12, reject_10_6_16,
    reject_10_6_32, reject_10_6_33, reject_10_6_40, reject_10_6_41,
    reject_10_6_44, reject_10_12_908, reject_10_12_972, reject_10_12_2094,
    reject_11_5_10, reject_12_4_1, reject_12_4_4, reject_12_4_6,
    reject_12_4_10, reject_13_4_5, reject_13_9_0, reject_13_9_1,
    reject_13_9_4, reject_13_9_5, reject_13_9_8, reject_13_9_12,
    reject_13_9_13, reject_13_9_20, reject_13_9_21, reject_13_9_24,
    reject_13_9_28, reject_13_9_29, reject_13_9_33, reject_13_9_36,
    reject_13_9_37, reject_13_9_41, reject_13_9_44, reject_13_9_49,
    reject_13_9_52, reject_13_9_53, reject_13_9_57, reject_13_9_60,
    reject_13_9_61, reject_13_9_64, reject_13_9_68, reject_13_9_72,
    reject_13_9_76, reject_13_9_80, reject_13_9_84, reject_13_9_88,
    reject_13_9_96, reject_13_9_100, reject_13_9_101, reject_13_9_104,
    reject_13_9_108, reject_13_9_109, reject_13_9_128, reject_13_9_129,
    reject_13_9_132, reject_13_9_133, reject_13_9_137, reject_13_9_140,
    reject_13_9_144, reject_13_9_145, reject_13_9_152, reject_13_9_153,
    reject_13_9_156, reject_13_9_160, reject_13_9_164, reject_13_9_165,
    reject_13_9_168, reject_13_9_172, reject_13_9_173, reject_13_9_176,
    reject_13_9_180, reject_13_9_181, reject_13_9_184, reject_13_9_188,
    reject_13_9_189, reject_13_9_192, reject_13_9_193, reject_13_9_196,
    reject_13_9_200, reject_13_9_204, reject_13_9_208, reject_13_9_212,
    reject_13_9_216, reject_13_9_220, reject_13_9_228, reject_13_9_236,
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
    reject_19_3_2, reject_19_13_3235, reject_21_11_33, reject_21_11_35,
    reject_21_11_37, reject_21_11_39, reject_21_11_801, reject_21_11_803,
    reject_21_11_805, reject_21_11_807, reject_21_11_808, reject_21_11_809,
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
    Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    ↓reduceDIte, pure_bind, and_self, eq_self]

private theorem pass5 (real : Type) [SailReal real] (x : Fields) (pc : Int) :
    ArmFull.Functions.__DecodeA64_SVE__seg5 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg6 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg7 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg8 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg9 pc (encode x) = pure true := by
  have rejectWord_623677440 : (encode x == 623677440#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have h := encode_mask x
    rw [e] at h
    contradiction
  have slice_13_1 : (encode x).extractLsb' 13 1 = 1#1 := by
    exact sliceOfMask (lo := 13) (len := 1) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_14_2 : (encode x).extractLsb' 14 2 = 3#2 := by
    exact sliceOfMask (lo := 14) (len := 2) (encode_mask x) (by decide)
  have slice_23_9 : (encode x).extractLsb' 23 9 = 456#9 := by
    exact sliceOfMask (lo := 23) (len := 9) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 228#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_4_28_38899264 : ((encode x).extractLsb' 4 28 == 38899264#28) = false := by
    exact rejectMaskedSlice (lo := 4) (hi := 31) (bit := 20) (38899264#28)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_4_28_38903552 : ((encode x).extractLsb' 4 28 == 38903552#28) = false := by
    exact rejectMaskedSlice (lo := 4) (hi := 31) (bit := 20) (38903552#28)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_32 : ((encode x).extractLsb' 9 7 == 32#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 13) (32#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_34 : ((encode x).extractLsb' 9 7 == 34#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 13) (34#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_36 : ((encode x).extractLsb' 9 7 == 36#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 13) (36#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_38 : ((encode x).extractLsb' 9 7 == 38#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 13) (38#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_40 : ((encode x).extractLsb' 9 7 == 40#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 13) (40#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_42 : ((encode x).extractLsb' 9 7 == 42#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 13) (42#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5184 : ((encode x).extractLsb' 9 13 == 5184#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5184#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5188 : ((encode x).extractLsb' 9 13 == 5188#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5188#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5190 : ((encode x).extractLsb' 9 13 == 5190#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5190#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5312 : ((encode x).extractLsb' 9 13 == 5312#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5312#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5316 : ((encode x).extractLsb' 9 13 == 5316#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5316#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5318 : ((encode x).extractLsb' 9 13 == 5318#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5318#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5440 : ((encode x).extractLsb' 9 13 == 5440#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5440#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5444 : ((encode x).extractLsb' 9 13 == 5444#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5444#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5446 : ((encode x).extractLsb' 9 13 == 5446#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5446#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5568 : ((encode x).extractLsb' 9 13 == 5568#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5568#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5572 : ((encode x).extractLsb' 9 13 == 5572#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5572#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5574 : ((encode x).extractLsb' 9 13 == 5574#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5574#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5696 : ((encode x).extractLsb' 9 13 == 5696#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5696#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5700 : ((encode x).extractLsb' 9 13 == 5700#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5700#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5824 : ((encode x).extractLsb' 9 13 == 5824#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5824#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5828 : ((encode x).extractLsb' 9 13 == 5828#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5828#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_6688 : ((encode x).extractLsb' 9 13 == 6688#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (6688#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_23_170016 : ((encode x).extractLsb' 9 23 == 170016#23) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 31) (bit := 13) (170016#23)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_23_170144 : ((encode x).extractLsb' 9 23 == 170144#23) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 31) (bit := 13) (170144#23)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_23_1215608 : ((encode x).extractLsb' 9 23 == 1215608#23) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 31) (bit := 20) (1215608#23)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_23_1217608 : ((encode x).extractLsb' 9 23 == 1217608#23) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 31) (bit := 13) (1217608#23)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_23_1223800 : ((encode x).extractLsb' 9 23 == 1223800#23) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 31) (bit := 20) (1223800#23)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_0 : ((encode x).extractLsb' 10 6 == 0#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (0#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_1 : ((encode x).extractLsb' 10 6 == 1#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (1#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_2 : ((encode x).extractLsb' 10 6 == 2#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (2#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_3 : ((encode x).extractLsb' 10 6 == 3#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (3#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_6 : ((encode x).extractLsb' 10 6 == 6#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (6#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_7 : ((encode x).extractLsb' 10 6 == 7#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (7#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_8 : ((encode x).extractLsb' 10 6 == 8#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (8#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_10 : ((encode x).extractLsb' 10 6 == 10#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (10#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_12 : ((encode x).extractLsb' 10 6 == 12#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (12#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_16 : ((encode x).extractLsb' 10 6 == 16#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (16#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_17 : ((encode x).extractLsb' 10 6 == 17#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (17#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_18 : ((encode x).extractLsb' 10 6 == 18#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (18#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_19 : ((encode x).extractLsb' 10 6 == 19#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (19#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_24 : ((encode x).extractLsb' 10 6 == 24#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (24#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_25 : ((encode x).extractLsb' 10 6 == 25#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (25#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_26 : ((encode x).extractLsb' 10 6 == 26#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (26#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_27 : ((encode x).extractLsb' 10 6 == 27#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (27#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_28 : ((encode x).extractLsb' 10 6 == 28#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (28#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_29 : ((encode x).extractLsb' 10 6 == 29#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (29#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_48 : ((encode x).extractLsb' 10 6 == 48#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (48#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_49 : ((encode x).extractLsb' 10 6 == 49#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (49#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_50 : ((encode x).extractLsb' 10 6 == 50#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (50#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_51 : ((encode x).extractLsb' 10 6 == 51#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (51#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_1592 : ((encode x).extractLsb' 10 12 == 1592#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 20) (1592#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_1656 : ((encode x).extractLsb' 10 12 == 1656#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 20) (1656#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_2062 : ((encode x).extractLsb' 10 12 == 2062#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (2062#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_3086 : ((encode x).extractLsb' 10 12 == 3086#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (3086#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_3150 : ((encode x).extractLsb' 10 12 == 3150#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (3150#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_3214 : ((encode x).extractLsb' 10 12 == 3214#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (3214#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_3278 : ((encode x).extractLsb' 10 12 == 3278#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (3278#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_3598 : ((encode x).extractLsb' 10 12 == 3598#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (3598#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_67631 : ((encode x).extractLsb' 10 22 == 67631#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 14) (67631#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_1 : ((encode x).extractLsb' 13 9 == 1#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (1#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_9 : ((encode x).extractLsb' 13 9 == 9#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (9#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_65 : ((encode x).extractLsb' 13 9 == 65#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (65#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_73 : ((encode x).extractLsb' 13 9 == 73#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (73#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_81 : ((encode x).extractLsb' 13 9 == 81#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (81#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_89 : ((encode x).extractLsb' 13 9 == 89#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (89#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_133 : ((encode x).extractLsb' 13 9 == 133#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (133#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_141 : ((encode x).extractLsb' 13 9 == 141#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (141#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_149 : ((encode x).extractLsb' 13 9 == 149#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (149#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_157 : ((encode x).extractLsb' 13 9 == 157#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (157#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_165 : ((encode x).extractLsb' 13 9 == 165#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (165#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_173 : ((encode x).extractLsb' 13 9 == 173#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (173#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_193 : ((encode x).extractLsb' 13 9 == 193#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (193#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_201 : ((encode x).extractLsb' 13 9 == 201#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (201#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_209 : ((encode x).extractLsb' 13 9 == 209#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (209#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_260 : ((encode x).extractLsb' 13 9 == 260#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (260#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_261 : ((encode x).extractLsb' 13 9 == 261#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (261#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_268 : ((encode x).extractLsb' 13 9 == 268#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (268#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_269 : ((encode x).extractLsb' 13 9 == 269#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (269#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_276 : ((encode x).extractLsb' 13 9 == 276#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (276#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_284 : ((encode x).extractLsb' 13 9 == 284#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (284#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_292 : ((encode x).extractLsb' 13 9 == 292#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (292#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_300 : ((encode x).extractLsb' 13 9 == 300#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (300#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_308 : ((encode x).extractLsb' 13 9 == 308#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (308#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_324 : ((encode x).extractLsb' 13 9 == 324#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (324#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_325 : ((encode x).extractLsb' 13 9 == 325#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (325#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_332 : ((encode x).extractLsb' 13 9 == 332#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (332#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_340 : ((encode x).extractLsb' 13 9 == 340#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (340#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_348 : ((encode x).extractLsb' 13 9 == 348#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (348#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_356 : ((encode x).extractLsb' 13 9 == 356#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (356#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_364 : ((encode x).extractLsb' 13 9 == 364#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (364#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_389 : ((encode x).extractLsb' 13 9 == 389#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (389#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_397 : ((encode x).extractLsb' 13 9 == 397#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (397#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_462 : ((encode x).extractLsb' 13 9 == 462#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (462#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_8_130 : ((encode x).extractLsb' 14 8 == 130#8) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 21) (bit := 14) (130#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_8_227 : ((encode x).extractLsb' 14 8 == 227#8) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 21) (bit := 20) (227#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_18_37953 : ((encode x).extractLsb' 14 18 == 37953#18) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 31) (bit := 15) (37953#18)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_18_38209 : ((encode x).extractLsb' 14 18 == 38209#18) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 31) (bit := 15) (38209#18)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_18_38211 : ((encode x).extractLsb' 14 18 == 38211#18) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 31) (bit := 20) (38211#18)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_18_38465 : ((encode x).extractLsb' 14 18 == 38465#18) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 31) (bit := 15) (38465#18)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_18_38721 : ((encode x).extractLsb' 14 18 == 38721#18) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 31) (bit := 15) (38721#18)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_17_5_8 : ((encode x).extractLsb' 17 5 == 8#5) = false := by
    exact rejectMaskedSlice (lo := 17) (hi := 21) (bit := 20) (8#5)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_320 : ((encode x).extractLsb' 18 14 == 320#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 24) (320#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_336 : ((encode x).extractLsb' 18 14 == 336#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 24) (336#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_352 : ((encode x).extractLsb' 18 14 == 352#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 23) (352#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_368 : ((encode x).extractLsb' 18 14 == 368#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 23) (368#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_2_1 : ((encode x).extractLsb' 20 2 == 1#2) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 21) (bit := 20) (1#2)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_66 : ((encode x).extractLsb' 20 12 == 66#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 29) (66#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_67 : ((encode x).extractLsb' 20 12 == 67#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (67#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_70 : ((encode x).extractLsb' 20 12 == 70#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 29) (70#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_71 : ((encode x).extractLsb' 20 12 == 71#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (71#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_74 : ((encode x).extractLsb' 20 12 == 74#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (74#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_75 : ((encode x).extractLsb' 20 12 == 75#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (75#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_78 : ((encode x).extractLsb' 20 12 == 78#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (78#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_79 : ((encode x).extractLsb' 20 12 == 79#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (79#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_592 : ((encode x).extractLsb' 20 12 == 592#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (592#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_596 : ((encode x).extractLsb' 20 12 == 596#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (596#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_41 : ((encode x).extractLsb' 21 11 == 41#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (41#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_43 : ((encode x).extractLsb' 21 11 == 43#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (43#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_45 : ((encode x).extractLsb' 21 11 == 45#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (45#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg5, ArmFull.Functions.__DecodeA64_SVE__seg6, ArmFull.Functions.__DecodeA64_SVE__seg7, ArmFull.Functions.__DecodeA64_SVE__seg8,
    ArmFull.Functions.__DecodeA64_SVE__seg9, rejectWord_623677440, slice_13_1, slice_13_3,
    slice_14_2, slice_23_9, slice_24_8, reject_4_28_38899264,
    reject_4_28_38903552, reject_9_7_32, reject_9_7_34, reject_9_7_36,
    reject_9_7_38, reject_9_7_40, reject_9_7_42, reject_9_13_5184,
    reject_9_13_5188, reject_9_13_5190, reject_9_13_5312, reject_9_13_5316,
    reject_9_13_5318, reject_9_13_5440, reject_9_13_5444, reject_9_13_5446,
    reject_9_13_5568, reject_9_13_5572, reject_9_13_5574, reject_9_13_5696,
    reject_9_13_5700, reject_9_13_5824, reject_9_13_5828, reject_9_13_6688,
    reject_9_23_170016, reject_9_23_170144, reject_9_23_1215608, reject_9_23_1217608,
    reject_9_23_1223800, reject_10_6_0, reject_10_6_1, reject_10_6_2,
    reject_10_6_3, reject_10_6_6, reject_10_6_7, reject_10_6_8,
    reject_10_6_10, reject_10_6_12, reject_10_6_16, reject_10_6_17,
    reject_10_6_18, reject_10_6_19, reject_10_6_24, reject_10_6_25,
    reject_10_6_26, reject_10_6_27, reject_10_6_28, reject_10_6_29,
    reject_10_6_48, reject_10_6_49, reject_10_6_50, reject_10_6_51,
    reject_10_12_1592, reject_10_12_1656, reject_10_12_2062, reject_10_12_3086,
    reject_10_12_3150, reject_10_12_3214, reject_10_12_3278, reject_10_12_3598,
    reject_10_22_67631, reject_13_9_1, reject_13_9_9, reject_13_9_65,
    reject_13_9_73, reject_13_9_81, reject_13_9_89, reject_13_9_133,
    reject_13_9_141, reject_13_9_149, reject_13_9_157, reject_13_9_165,
    reject_13_9_173, reject_13_9_193, reject_13_9_201, reject_13_9_209,
    reject_13_9_260, reject_13_9_261, reject_13_9_268, reject_13_9_269,
    reject_13_9_276, reject_13_9_284, reject_13_9_292, reject_13_9_300,
    reject_13_9_308, reject_13_9_324, reject_13_9_325, reject_13_9_332,
    reject_13_9_340, reject_13_9_348, reject_13_9_356, reject_13_9_364,
    reject_13_9_389, reject_13_9_397, reject_13_9_462, reject_14_8_130,
    reject_14_8_227, reject_14_18_37953, reject_14_18_38209, reject_14_18_38211,
    reject_14_18_38465, reject_14_18_38721, reject_17_5_8, reject_18_14_320,
    reject_18_14_336, reject_18_14_352, reject_18_14_368, reject_20_2_1,
    reject_20_12_66, reject_20_12_67, reject_20_12_70, reject_20_12_71,
    reject_20_12_74, reject_20_12_75, reject_20_12_78, reject_20_12_79,
    reject_20_12_592, reject_20_12_596, reject_21_11_41, reject_21_11_43,
    reject_21_11_45, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Nat.reduceSub, Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, ↓reduceDIte, pure_bind, and_self,
    eq_self]

private theorem pass10 (real : Type) [SailReal real] (x : Fields) (pc : Int) :
    ArmFull.Functions.__DecodeA64_SVE__seg10 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg11 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg12 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg13 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg14 pc (encode x) = pure true := by
  have slice_14_2 : (encode x).extractLsb' 14 2 = 3#2 := by
    exact sliceOfMask (lo := 14) (len := 2) (encode_mask x) (by decide)
  have slice_23_9 : (encode x).extractLsb' 23 9 = 456#9 := by
    exact sliceOfMask (lo := 23) (len := 9) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 228#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_9_13_3298 : ((encode x).extractLsb' 9 13 == 3298#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (3298#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_23_1223776 : ((encode x).extractLsb' 9 23 == 1223776#23) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 31) (bit := 13) (1223776#23)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_0 : ((encode x).extractLsb' 10 6 == 0#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (0#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_1 : ((encode x).extractLsb' 10 6 == 1#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (1#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_2 : ((encode x).extractLsb' 10 6 == 2#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (2#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_3 : ((encode x).extractLsb' 10 6 == 3#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (3#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_4 : ((encode x).extractLsb' 10 6 == 4#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (4#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_5 : ((encode x).extractLsb' 10 6 == 5#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (5#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_6 : ((encode x).extractLsb' 10 6 == 6#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (6#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_7 : ((encode x).extractLsb' 10 6 == 7#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (7#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_8 : ((encode x).extractLsb' 10 6 == 8#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (8#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_9 : ((encode x).extractLsb' 10 6 == 9#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (9#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_10 : ((encode x).extractLsb' 10 6 == 10#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (10#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_11 : ((encode x).extractLsb' 10 6 == 11#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (11#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_12 : ((encode x).extractLsb' 10 6 == 12#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (12#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_13 : ((encode x).extractLsb' 10 6 == 13#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (13#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_14 : ((encode x).extractLsb' 10 6 == 14#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (14#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_15 : ((encode x).extractLsb' 10 6 == 15#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (15#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_16 : ((encode x).extractLsb' 10 6 == 16#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (16#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_17 : ((encode x).extractLsb' 10 6 == 17#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (17#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_18 : ((encode x).extractLsb' 10 6 == 18#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (18#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_19 : ((encode x).extractLsb' 10 6 == 19#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (19#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_20 : ((encode x).extractLsb' 10 6 == 20#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (20#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_21 : ((encode x).extractLsb' 10 6 == 21#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (21#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_22 : ((encode x).extractLsb' 10 6 == 22#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (22#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_23 : ((encode x).extractLsb' 10 6 == 23#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (23#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_24 : ((encode x).extractLsb' 10 6 == 24#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (24#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_25 : ((encode x).extractLsb' 10 6 == 25#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (25#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_26 : ((encode x).extractLsb' 10 6 == 26#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (26#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_27 : ((encode x).extractLsb' 10 6 == 27#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (27#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_28 : ((encode x).extractLsb' 10 6 == 28#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (28#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_29 : ((encode x).extractLsb' 10 6 == 29#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (29#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_30 : ((encode x).extractLsb' 10 6 == 30#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (30#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_31 : ((encode x).extractLsb' 10 6 == 31#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (31#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_32 : ((encode x).extractLsb' 10 6 == 32#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (32#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_33 : ((encode x).extractLsb' 10 6 == 33#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (33#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_34 : ((encode x).extractLsb' 10 6 == 34#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (34#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_35 : ((encode x).extractLsb' 10 6 == 35#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (35#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_36 : ((encode x).extractLsb' 10 6 == 36#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (36#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_37 : ((encode x).extractLsb' 10 6 == 37#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (37#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_39 : ((encode x).extractLsb' 10 6 == 39#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (39#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_40 : ((encode x).extractLsb' 10 6 == 40#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (40#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_41 : ((encode x).extractLsb' 10 6 == 41#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (41#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_42 : ((encode x).extractLsb' 10 6 == 42#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (42#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_43 : ((encode x).extractLsb' 10 6 == 43#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (43#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_48 : ((encode x).extractLsb' 10 6 == 48#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (48#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_49 : ((encode x).extractLsb' 10 6 == 49#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (49#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_50 : ((encode x).extractLsb' 10 6 == 50#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (50#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_51 : ((encode x).extractLsb' 10 6 == 51#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (51#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_9_16 : ((encode x).extractLsb' 10 9 == 16#9) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 18) (bit := 13) (16#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_9_17 : ((encode x).extractLsb' 10 9 == 17#9) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 18) (bit := 13) (17#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_9_18 : ((encode x).extractLsb' 10 9 == 18#9) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 18) (bit := 13) (18#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_9_19 : ((encode x).extractLsb' 10 9 == 19#9) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 18) (bit := 13) (19#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_9_20 : ((encode x).extractLsb' 10 9 == 20#9) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 18) (bit := 13) (20#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_9_21 : ((encode x).extractLsb' 10 9 == 21#9) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 18) (bit := 13) (21#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_2318 : ((encode x).extractLsb' 10 12 == 2318#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (2318#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_3342 : ((encode x).extractLsb' 10 12 == 3342#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 14) (3342#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_11_27 : ((encode x).extractLsb' 11 11 == 27#11) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 21) (bit := 13) (27#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_11_59 : ((encode x).extractLsb' 11 11 == 59#11) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 21) (bit := 13) (59#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_21_38890 : ((encode x).extractLsb' 11 21 == 38890#21) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 31) (bit := 13) (38890#21)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_2 : ((encode x).extractLsb' 12 4 == 2#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 14) (2#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_6 : ((encode x).extractLsb' 12 4 == 6#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 15) (6#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_4 : ((encode x).extractLsb' 13 9 == 4#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (4#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_12 : ((encode x).extractLsb' 13 9 == 12#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (12#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_20 : ((encode x).extractLsb' 13 9 == 20#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (20#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_28 : ((encode x).extractLsb' 13 9 == 28#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (28#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_36 : ((encode x).extractLsb' 13 9 == 36#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (36#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_37 : ((encode x).extractLsb' 13 9 == 37#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (37#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_45 : ((encode x).extractLsb' 13 9 == 45#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (45#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_52 : ((encode x).extractLsb' 13 9 == 52#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (52#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_60 : ((encode x).extractLsb' 13 9 == 60#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (60#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_68 : ((encode x).extractLsb' 13 9 == 68#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (68#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_69 : ((encode x).extractLsb' 13 9 == 69#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (69#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_76 : ((encode x).extractLsb' 13 9 == 76#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (76#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_77 : ((encode x).extractLsb' 13 9 == 77#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (77#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_84 : ((encode x).extractLsb' 13 9 == 84#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (84#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_92 : ((encode x).extractLsb' 13 9 == 92#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (92#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_100 : ((encode x).extractLsb' 13 9 == 100#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (100#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_108 : ((encode x).extractLsb' 13 9 == 108#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (108#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_116 : ((encode x).extractLsb' 13 9 == 116#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (116#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_124 : ((encode x).extractLsb' 13 9 == 124#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (124#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_141 : ((encode x).extractLsb' 13 9 == 141#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (141#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_165 : ((encode x).extractLsb' 13 9 == 165#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (165#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_173 : ((encode x).extractLsb' 13 9 == 173#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (173#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_181 : ((encode x).extractLsb' 13 9 == 181#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (181#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_189 : ((encode x).extractLsb' 13 9 == 189#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (189#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_196 : ((encode x).extractLsb' 13 9 == 196#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (196#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_197 : ((encode x).extractLsb' 13 9 == 197#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (197#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_204 : ((encode x).extractLsb' 13 9 == 204#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (204#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_205 : ((encode x).extractLsb' 13 9 == 205#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (205#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_213 : ((encode x).extractLsb' 13 9 == 213#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (213#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_220 : ((encode x).extractLsb' 13 9 == 220#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (220#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_221 : ((encode x).extractLsb' 13 9 == 221#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (221#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_229 : ((encode x).extractLsb' 13 9 == 229#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (229#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_237 : ((encode x).extractLsb' 13 9 == 237#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (237#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_245 : ((encode x).extractLsb' 13 9 == 245#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (245#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_316 : ((encode x).extractLsb' 13 9 == 316#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (316#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_18_37985 : ((encode x).extractLsb' 14 18 == 37985#18) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 31) (bit := 15) (37985#18)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_14_18_38241 : ((encode x).extractLsb' 14 18 == 38241#18) = false := by
    exact rejectMaskedSlice (lo := 14) (hi := 31) (bit := 15) (38241#18)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_592 : ((encode x).extractLsb' 20 12 == 592#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (592#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_596 : ((encode x).extractLsb' 20 12 == 596#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (596#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_600 : ((encode x).extractLsb' 20 12 == 600#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (600#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_604 : ((encode x).extractLsb' 20 12 == 604#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (604#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_33 : ((encode x).extractLsb' 21 11 == 33#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (33#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_544 : ((encode x).extractLsb' 21 11 == 544#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (544#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_548 : ((encode x).extractLsb' 21 11 == 548#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (548#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_549 : ((encode x).extractLsb' 21 11 == 549#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (549#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_551 : ((encode x).extractLsb' 21 11 == 551#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (551#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_552 : ((encode x).extractLsb' 21 11 == 552#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (552#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg10, ArmFull.Functions.__DecodeA64_SVE__seg11, ArmFull.Functions.__DecodeA64_SVE__seg12, ArmFull.Functions.__DecodeA64_SVE__seg13,
    ArmFull.Functions.__DecodeA64_SVE__seg14, slice_14_2, slice_23_9, slice_24_8,
    reject_9_13_3298, reject_9_23_1223776, reject_10_6_0, reject_10_6_1,
    reject_10_6_2, reject_10_6_3, reject_10_6_4, reject_10_6_5,
    reject_10_6_6, reject_10_6_7, reject_10_6_8, reject_10_6_9,
    reject_10_6_10, reject_10_6_11, reject_10_6_12, reject_10_6_13,
    reject_10_6_14, reject_10_6_15, reject_10_6_16, reject_10_6_17,
    reject_10_6_18, reject_10_6_19, reject_10_6_20, reject_10_6_21,
    reject_10_6_22, reject_10_6_23, reject_10_6_24, reject_10_6_25,
    reject_10_6_26, reject_10_6_27, reject_10_6_28, reject_10_6_29,
    reject_10_6_30, reject_10_6_31, reject_10_6_32, reject_10_6_33,
    reject_10_6_34, reject_10_6_35, reject_10_6_36, reject_10_6_37,
    reject_10_6_39, reject_10_6_40, reject_10_6_41, reject_10_6_42,
    reject_10_6_43, reject_10_6_48, reject_10_6_49, reject_10_6_50,
    reject_10_6_51, reject_10_9_16, reject_10_9_17, reject_10_9_18,
    reject_10_9_19, reject_10_9_20, reject_10_9_21, reject_10_12_2318,
    reject_10_12_3342, reject_11_11_27, reject_11_11_59, reject_11_21_38890,
    reject_12_4_2, reject_12_4_6, reject_13_9_4, reject_13_9_12,
    reject_13_9_20, reject_13_9_28, reject_13_9_36, reject_13_9_37,
    reject_13_9_45, reject_13_9_52, reject_13_9_60, reject_13_9_68,
    reject_13_9_69, reject_13_9_76, reject_13_9_77, reject_13_9_84,
    reject_13_9_92, reject_13_9_100, reject_13_9_108, reject_13_9_116,
    reject_13_9_124, reject_13_9_141, reject_13_9_165, reject_13_9_173,
    reject_13_9_181, reject_13_9_189, reject_13_9_196, reject_13_9_197,
    reject_13_9_204, reject_13_9_205, reject_13_9_213, reject_13_9_220,
    reject_13_9_221, reject_13_9_229, reject_13_9_237, reject_13_9_245,
    reject_13_9_316, reject_14_18_37985, reject_14_18_38241, reject_20_12_592,
    reject_20_12_596, reject_20_12_600, reject_20_12_604, reject_21_11_33,
    reject_21_11_544, reject_21_11_548, reject_21_11_549, reject_21_11_551,
    reject_21_11_552, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Nat.reduceSub, Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, ↓reduceDIte, pure_bind, and_self,
    eq_self]

private theorem pass15 (real : Type) [SailReal real] (x : Fields) (pc : Int) :
    ArmFull.Functions.__DecodeA64_SVE__seg15 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg16 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg17 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg18 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg19 pc (encode x) = pure true := by
  have slice_13_1 : (encode x).extractLsb' 13 1 = 1#1 := by
    exact sliceOfMask (lo := 13) (len := 1) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_14_1 : (encode x).extractLsb' 14 1 = 1#1 := by
    exact sliceOfMask (lo := 14) (len := 1) (encode_mask x) (by decide)
  have slice_14_2 : (encode x).extractLsb' 14 2 = 3#2 := by
    exact sliceOfMask (lo := 14) (len := 2) (encode_mask x) (by decide)
  have slice_23_9 : (encode x).extractLsb' 23 9 = 456#9 := by
    exact sliceOfMask (lo := 23) (len := 9) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 228#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_3_19_265986 : ((encode x).extractLsb' 3 19 == 265986#19) = false := by
    exact rejectMaskedSlice (lo := 3) (hi := 21) (bit := 15) (265986#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_5_27_36243200 : ((encode x).extractLsb' 5 27 == 36243200#27) = false := by
    exact rejectMaskedSlice (lo := 5) (hi := 31) (bit := 24) (36243200#27)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_5_27_36243232 : ((encode x).extractLsb' 5 27 == 36243232#27) = false := by
    exact rejectMaskedSlice (lo := 5) (hi := 31) (bit := 24) (36243232#27)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_8_156 : ((encode x).extractLsb' 9 8 == 156#8) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 16) (bit := 14) (156#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_4154 : ((encode x).extractLsb' 9 13 == 4154#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 15) (4154#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_23_169372 : ((encode x).extractLsb' 9 23 == 169372#23) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 31) (bit := 14) (169372#23)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_2 : ((encode x).extractLsb' 10 6 == 2#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (2#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_3 : ((encode x).extractLsb' 10 6 == 3#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (3#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_4 : ((encode x).extractLsb' 10 6 == 4#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (4#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_5 : ((encode x).extractLsb' 10 6 == 5#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (5#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_9 : ((encode x).extractLsb' 10 6 == 9#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (9#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_10 : ((encode x).extractLsb' 10 6 == 10#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (10#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_11 : ((encode x).extractLsb' 10 6 == 11#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (11#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_12 : ((encode x).extractLsb' 10 6 == 12#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (12#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_13 : ((encode x).extractLsb' 10 6 == 13#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (13#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_14 : ((encode x).extractLsb' 10 6 == 14#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (14#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_15 : ((encode x).extractLsb' 10 6 == 15#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (15#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_20 : ((encode x).extractLsb' 10 6 == 20#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (20#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_21 : ((encode x).extractLsb' 10 6 == 21#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (21#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_22 : ((encode x).extractLsb' 10 6 == 22#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (22#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_23 : ((encode x).extractLsb' 10 6 == 23#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (23#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_24 : ((encode x).extractLsb' 10 6 == 24#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (24#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_26 : ((encode x).extractLsb' 10 6 == 26#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (26#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_27 : ((encode x).extractLsb' 10 6 == 27#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 15) (27#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_36 : ((encode x).extractLsb' 10 6 == 36#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (36#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_37 : ((encode x).extractLsb' 10 6 == 37#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (37#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_38 : ((encode x).extractLsb' 10 6 == 38#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (38#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_40 : ((encode x).extractLsb' 10 6 == 40#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (40#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_44 : ((encode x).extractLsb' 10 6 == 44#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (44#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_45 : ((encode x).extractLsb' 10 6 == 45#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (45#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_46 : ((encode x).extractLsb' 10 6 == 46#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 14) (46#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_48 : ((encode x).extractLsb' 10 6 == 48#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (48#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_49 : ((encode x).extractLsb' 10 6 == 49#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (49#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_52 : ((encode x).extractLsb' 10 6 == 52#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (52#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_6_53 : ((encode x).extractLsb' 10 6 == 53#6) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 15) (bit := 13) (53#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_7_14 : ((encode x).extractLsb' 10 7 == 14#7) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 16) (bit := 14) (14#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_2076 : ((encode x).extractLsb' 10 12 == 2076#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 15) (2076#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_84622 : ((encode x).extractLsb' 10 22 == 84622#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 14) (84622#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_1132728 : ((encode x).extractLsb' 10 22 == 1132728#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 24) (1132728#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_1132729 : ((encode x).extractLsb' 10 22 == 1132729#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 24) (1132729#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_1132792 : ((encode x).extractLsb' 10 22 == 1132792#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 24) (1132792#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_1133648 : ((encode x).extractLsb' 10 22 == 1133648#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 13) (1133648#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_1133650 : ((encode x).extractLsb' 10 22 == 1133650#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 13) (1133650#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_1133652 : ((encode x).extractLsb' 10 22 == 1133652#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 13) (1133652#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_11_1040 : ((encode x).extractLsb' 11 11 == 1040#11) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 21) (bit := 13) (1040#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_1 : ((encode x).extractLsb' 12 4 == 1#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (1#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_2 : ((encode x).extractLsb' 12 4 == 2#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 14) (2#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_3 : ((encode x).extractLsb' 12 4 == 3#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 14) (3#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_4 : ((encode x).extractLsb' 12 4 == 4#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (4#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_6 : ((encode x).extractLsb' 12 4 == 6#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 15) (6#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_7 : ((encode x).extractLsb' 12 4 == 7#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 15) (7#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_8 : ((encode x).extractLsb' 12 4 == 8#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (8#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_9 : ((encode x).extractLsb' 12 4 == 9#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (9#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_10 : ((encode x).extractLsb' 12 4 == 10#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 14) (10#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_11 : ((encode x).extractLsb' 12 4 == 11#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 14) (11#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_12 : ((encode x).extractLsb' 12 4 == 12#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (12#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_4_13 : ((encode x).extractLsb' 12 4 == 13#4) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 15) (bit := 13) (13#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_5 : ((encode x).extractLsb' 13 9 == 5#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (5#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_13 : ((encode x).extractLsb' 13 9 == 13#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (13#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_41 : ((encode x).extractLsb' 13 9 == 41#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (41#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_97 : ((encode x).extractLsb' 13 9 == 97#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (97#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_105 : ((encode x).extractLsb' 13 9 == 105#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (105#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_113 : ((encode x).extractLsb' 13 9 == 113#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (113#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_121 : ((encode x).extractLsb' 13 9 == 121#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (121#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_132 : ((encode x).extractLsb' 13 9 == 132#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (132#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_140 : ((encode x).extractLsb' 13 9 == 140#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (140#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_148 : ((encode x).extractLsb' 13 9 == 148#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (148#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_156 : ((encode x).extractLsb' 13 9 == 156#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (156#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_164 : ((encode x).extractLsb' 13 9 == 164#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (164#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_172 : ((encode x).extractLsb' 13 9 == 172#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (172#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_180 : ((encode x).extractLsb' 13 9 == 180#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (180#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_188 : ((encode x).extractLsb' 13 9 == 188#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (188#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_196 : ((encode x).extractLsb' 13 9 == 196#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (196#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_204 : ((encode x).extractLsb' 13 9 == 204#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (204#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_212 : ((encode x).extractLsb' 13 9 == 212#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (212#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_220 : ((encode x).extractLsb' 13 9 == 220#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (220#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_225 : ((encode x).extractLsb' 13 9 == 225#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (225#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_228 : ((encode x).extractLsb' 13 9 == 228#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (228#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_233 : ((encode x).extractLsb' 13 9 == 233#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (233#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_236 : ((encode x).extractLsb' 13 9 == 236#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (236#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_241 : ((encode x).extractLsb' 13 9 == 241#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 14) (241#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_244 : ((encode x).extractLsb' 13 9 == 244#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (244#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_9_252 : ((encode x).extractLsb' 13 9 == 252#9) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 21) (bit := 13) (252#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_10612 : ((encode x).extractLsb' 13 19 == 10612#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 13) (10612#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_331 : ((encode x).extractLsb' 18 14 == 331#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 24) (331#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_19_13_173 : ((encode x).extractLsb' 19 13 == 173#13) = false := by
    exact rejectMaskedSlice (lo := 19) (hi := 31) (bit := 24) (173#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_86 : ((encode x).extractLsb' 20 12 == 86#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (86#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_1115 : ((encode x).extractLsb' 20 12 == 1115#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (1115#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_33 : ((encode x).extractLsb' 21 11 == 33#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (33#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_35 : ((encode x).extractLsb' 21 11 == 35#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (35#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_37 : ((encode x).extractLsb' 21 11 == 37#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (37#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_39 : ((encode x).extractLsb' 21 11 == 39#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (39#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_41 : ((encode x).extractLsb' 21 11 == 41#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (41#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_549 : ((encode x).extractLsb' 21 11 == 549#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (549#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_551 : ((encode x).extractLsb' 21 11 == 551#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (551#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_552 : ((encode x).extractLsb' 21 11 == 552#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (552#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_553 : ((encode x).extractLsb' 21 11 == 553#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (553#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_556 : ((encode x).extractLsb' 21 11 == 556#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (556#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_558 : ((encode x).extractLsb' 21 11 == 558#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (558#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg15, ArmFull.Functions.__DecodeA64_SVE__seg16, ArmFull.Functions.__DecodeA64_SVE__seg17, ArmFull.Functions.__DecodeA64_SVE__seg18,
    ArmFull.Functions.__DecodeA64_SVE__seg19, slice_13_1, slice_13_3, slice_14_1,
    slice_14_2, slice_23_9, slice_24_8, reject_3_19_265986,
    reject_5_27_36243200, reject_5_27_36243232, reject_9_8_156, reject_9_13_4154,
    reject_9_23_169372, reject_10_6_2, reject_10_6_3, reject_10_6_4,
    reject_10_6_5, reject_10_6_9, reject_10_6_10, reject_10_6_11,
    reject_10_6_12, reject_10_6_13, reject_10_6_14, reject_10_6_15,
    reject_10_6_20, reject_10_6_21, reject_10_6_22, reject_10_6_23,
    reject_10_6_24, reject_10_6_26, reject_10_6_27, reject_10_6_36,
    reject_10_6_37, reject_10_6_38, reject_10_6_40, reject_10_6_44,
    reject_10_6_45, reject_10_6_46, reject_10_6_48, reject_10_6_49,
    reject_10_6_52, reject_10_6_53, reject_10_7_14, reject_10_12_2076,
    reject_10_22_84622, reject_10_22_1132728, reject_10_22_1132729, reject_10_22_1132792,
    reject_10_22_1133648, reject_10_22_1133650, reject_10_22_1133652, reject_11_11_1040,
    reject_12_4_1, reject_12_4_2, reject_12_4_3, reject_12_4_4,
    reject_12_4_6, reject_12_4_7, reject_12_4_8, reject_12_4_9,
    reject_12_4_10, reject_12_4_11, reject_12_4_12, reject_12_4_13,
    reject_13_9_5, reject_13_9_13, reject_13_9_41, reject_13_9_97,
    reject_13_9_105, reject_13_9_113, reject_13_9_121, reject_13_9_132,
    reject_13_9_140, reject_13_9_148, reject_13_9_156, reject_13_9_164,
    reject_13_9_172, reject_13_9_180, reject_13_9_188, reject_13_9_196,
    reject_13_9_204, reject_13_9_212, reject_13_9_220, reject_13_9_225,
    reject_13_9_228, reject_13_9_233, reject_13_9_236, reject_13_9_241,
    reject_13_9_244, reject_13_9_252, reject_13_19_10612, reject_18_14_331,
    reject_19_13_173, reject_20_12_86, reject_20_12_1115, reject_21_11_33,
    reject_21_11_35, reject_21_11_37, reject_21_11_39, reject_21_11_41,
    reject_21_11_549, reject_21_11_551, reject_21_11_552, reject_21_11_553,
    reject_21_11_556, reject_21_11_558, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, Sail.BitVec.slice,
    BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
    Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure_bind,
    and_self, eq_self]

private theorem pass20 (real : Type) [SailReal real] (x : Fields) (pc : Int) :
    ArmFull.Functions.__DecodeA64_SVE__seg20 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg21 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg22 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg23 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg24 pc (encode x) = pure true := by
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_23_2 : (encode x).extractLsb' 23 2 = 0#2 := by
    exact sliceOfMask (lo := 23) (len := 2) (encode_mask x) (by decide)
  have slice_23_9 : (encode x).extractLsb' 23 9 = 456#9 := by
    exact sliceOfMask (lo := 23) (len := 9) (encode_mask x) (by decide)
  have reject_20_12_2624 : ((encode x).extractLsb' 20 12 == 2624#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 30) (2624#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2625 : ((encode x).extractLsb' 20 12 == 2625#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2625#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2626 : ((encode x).extractLsb' 20 12 == 2626#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 30) (2626#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2627 : ((encode x).extractLsb' 20 12 == 2627#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2627#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2628 : ((encode x).extractLsb' 20 12 == 2628#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 30) (2628#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2629 : ((encode x).extractLsb' 20 12 == 2629#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2629#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2630 : ((encode x).extractLsb' 20 12 == 2630#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 30) (2630#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2631 : ((encode x).extractLsb' 20 12 == 2631#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2631#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2632 : ((encode x).extractLsb' 20 12 == 2632#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (2632#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2633 : ((encode x).extractLsb' 20 12 == 2633#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2633#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2634 : ((encode x).extractLsb' 20 12 == 2634#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (2634#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2635 : ((encode x).extractLsb' 20 12 == 2635#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2635#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2636 : ((encode x).extractLsb' 20 12 == 2636#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (2636#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2637 : ((encode x).extractLsb' 20 12 == 2637#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2637#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2638 : ((encode x).extractLsb' 20 12 == 2638#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (2638#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2639 : ((encode x).extractLsb' 20 12 == 2639#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2639#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2640 : ((encode x).extractLsb' 20 12 == 2640#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (2640#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2641 : ((encode x).extractLsb' 20 12 == 2641#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2641#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2642 : ((encode x).extractLsb' 20 12 == 2642#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (2642#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2643 : ((encode x).extractLsb' 20 12 == 2643#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2643#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2644 : ((encode x).extractLsb' 20 12 == 2644#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (2644#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2645 : ((encode x).extractLsb' 20 12 == 2645#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2645#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2646 : ((encode x).extractLsb' 20 12 == 2646#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (2646#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2647 : ((encode x).extractLsb' 20 12 == 2647#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2647#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2648 : ((encode x).extractLsb' 20 12 == 2648#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (2648#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2649 : ((encode x).extractLsb' 20 12 == 2649#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2649#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2650 : ((encode x).extractLsb' 20 12 == 2650#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (2650#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2651 : ((encode x).extractLsb' 20 12 == 2651#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2651#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2652 : ((encode x).extractLsb' 20 12 == 2652#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (2652#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2653 : ((encode x).extractLsb' 20 12 == 2653#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2653#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2654 : ((encode x).extractLsb' 20 12 == 2654#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 23) (2654#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_2655 : ((encode x).extractLsb' 20 12 == 2655#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (2655#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1056 : ((encode x).extractLsb' 21 11 == 1056#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (1056#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1057 : ((encode x).extractLsb' 21 11 == 1057#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (1057#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1060 : ((encode x).extractLsb' 21 11 == 1060#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1060#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1061 : ((encode x).extractLsb' 21 11 == 1061#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1061#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1064 : ((encode x).extractLsb' 21 11 == 1064#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1064#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1065 : ((encode x).extractLsb' 21 11 == 1065#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1065#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1068 : ((encode x).extractLsb' 21 11 == 1068#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1068#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1312 : ((encode x).extractLsb' 21 11 == 1312#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 30) (1312#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1313 : ((encode x).extractLsb' 21 11 == 1313#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 30) (1313#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1314 : ((encode x).extractLsb' 21 11 == 1314#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 30) (1314#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1315 : ((encode x).extractLsb' 21 11 == 1315#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 30) (1315#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1316 : ((encode x).extractLsb' 21 11 == 1316#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1316#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1317 : ((encode x).extractLsb' 21 11 == 1317#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1317#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1318 : ((encode x).extractLsb' 21 11 == 1318#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1318#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1319 : ((encode x).extractLsb' 21 11 == 1319#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1319#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1320 : ((encode x).extractLsb' 21 11 == 1320#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1320#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1321 : ((encode x).extractLsb' 21 11 == 1321#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1321#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1322 : ((encode x).extractLsb' 21 11 == 1322#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1322#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1323 : ((encode x).extractLsb' 21 11 == 1323#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1323#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1324 : ((encode x).extractLsb' 21 11 == 1324#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1324#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1325 : ((encode x).extractLsb' 21 11 == 1325#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1325#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1326 : ((encode x).extractLsb' 21 11 == 1326#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1326#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1327 : ((encode x).extractLsb' 21 11 == 1327#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1327#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1568 : ((encode x).extractLsb' 21 11 == 1568#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (1568#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1572 : ((encode x).extractLsb' 21 11 == 1572#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1572#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1576 : ((encode x).extractLsb' 21 11 == 1576#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1576#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_22_10_529 : ((encode x).extractLsb' 22 10 == 529#10) = false := by
    exact rejectMaskedSlice (lo := 22) (hi := 31) (bit := 29) (529#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_22_10_531 : ((encode x).extractLsb' 22 10 == 531#10) = false := by
    exact rejectMaskedSlice (lo := 22) (hi := 31) (bit := 23) (531#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_22_10_533 : ((encode x).extractLsb' 22 10 == 533#10) = false := by
    exact rejectMaskedSlice (lo := 22) (hi := 31) (bit := 24) (533#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_22_10_534 : ((encode x).extractLsb' 22 10 == 534#10) = false := by
    exact rejectMaskedSlice (lo := 22) (hi := 31) (bit := 23) (534#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_22_10_535 : ((encode x).extractLsb' 22 10 == 535#10) = false := by
    exact rejectMaskedSlice (lo := 22) (hi := 31) (bit := 23) (535#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg20, ArmFull.Functions.__DecodeA64_SVE__seg21, ArmFull.Functions.__DecodeA64_SVE__seg22, ArmFull.Functions.__DecodeA64_SVE__seg23,
    ArmFull.Functions.__DecodeA64_SVE__seg24, slice_13_3, slice_23_2, slice_23_9,
    reject_20_12_2624, reject_20_12_2625, reject_20_12_2626, reject_20_12_2627,
    reject_20_12_2628, reject_20_12_2629, reject_20_12_2630, reject_20_12_2631,
    reject_20_12_2632, reject_20_12_2633, reject_20_12_2634, reject_20_12_2635,
    reject_20_12_2636, reject_20_12_2637, reject_20_12_2638, reject_20_12_2639,
    reject_20_12_2640, reject_20_12_2641, reject_20_12_2642, reject_20_12_2643,
    reject_20_12_2644, reject_20_12_2645, reject_20_12_2646, reject_20_12_2647,
    reject_20_12_2648, reject_20_12_2649, reject_20_12_2650, reject_20_12_2651,
    reject_20_12_2652, reject_20_12_2653, reject_20_12_2654, reject_20_12_2655,
    reject_21_11_1056, reject_21_11_1057, reject_21_11_1060, reject_21_11_1061,
    reject_21_11_1064, reject_21_11_1065, reject_21_11_1068, reject_21_11_1312,
    reject_21_11_1313, reject_21_11_1314, reject_21_11_1315, reject_21_11_1316,
    reject_21_11_1317, reject_21_11_1318, reject_21_11_1319, reject_21_11_1320,
    reject_21_11_1321, reject_21_11_1322, reject_21_11_1323, reject_21_11_1324,
    reject_21_11_1325, reject_21_11_1326, reject_21_11_1327, reject_21_11_1568,
    reject_21_11_1572, reject_21_11_1576, reject_22_10_529, reject_22_10_531,
    reject_22_10_533, reject_22_10_534, reject_22_10_535, Sail.BitVec.castWidth_eq,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true,
    Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    pure_bind, and_self, eq_self]

private theorem pass25 (real : Type) [SailReal real] (x : Fields) (pc : Int) :
    ArmFull.Functions.__DecodeA64_SVE__seg25 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg26 pc (encode x) = pure true := by
  have slice_13_1 : (encode x).extractLsb' 13 1 = 1#1 := by
    exact sliceOfMask (lo := 13) (len := 1) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_14_1 : (encode x).extractLsb' 14 1 = 1#1 := by
    exact sliceOfMask (lo := 14) (len := 1) (encode_mask x) (by decide)
  have slice_15_1 : (encode x).extractLsb' 15 1 = 1#1 := by
    exact sliceOfMask (lo := 15) (len := 1) (encode_mask x) (by decide)
  have slice_23_2 : (encode x).extractLsb' 23 2 = 0#2 := by
    exact sliceOfMask (lo := 23) (len := 2) (encode_mask x) (by decide)
  have slice_23_9 : (encode x).extractLsb' 23 9 = 456#9 := by
    exact sliceOfMask (lo := 23) (len := 9) (encode_mask x) (by decide)
  have reject_21_11_1569 : ((encode x).extractLsb' 21 11 == 1569#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (1569#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1570 : ((encode x).extractLsb' 21 11 == 1570#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (1570#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1571 : ((encode x).extractLsb' 21 11 == 1571#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (1571#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1573 : ((encode x).extractLsb' 21 11 == 1573#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1573#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1574 : ((encode x).extractLsb' 21 11 == 1574#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1574#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1575 : ((encode x).extractLsb' 21 11 == 1575#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1575#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1577 : ((encode x).extractLsb' 21 11 == 1577#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1577#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1578 : ((encode x).extractLsb' 21 11 == 1578#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1578#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1579 : ((encode x).extractLsb' 21 11 == 1579#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1579#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1580 : ((encode x).extractLsb' 21 11 == 1580#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1580#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1581 : ((encode x).extractLsb' 21 11 == 1581#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1581#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1582 : ((encode x).extractLsb' 21 11 == 1582#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1582#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1583 : ((encode x).extractLsb' 21 11 == 1583#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1583#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1828 : ((encode x).extractLsb' 21 11 == 1828#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1828#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1829 : ((encode x).extractLsb' 21 11 == 1829#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1829#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1830 : ((encode x).extractLsb' 21 11 == 1830#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1830#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1831 : ((encode x).extractLsb' 21 11 == 1831#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1831#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1832 : ((encode x).extractLsb' 21 11 == 1832#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1832#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1833 : ((encode x).extractLsb' 21 11 == 1833#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1833#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1834 : ((encode x).extractLsb' 21 11 == 1834#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1834#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1835 : ((encode x).extractLsb' 21 11 == 1835#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1835#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1836 : ((encode x).extractLsb' 21 11 == 1836#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1836#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1837 : ((encode x).extractLsb' 21 11 == 1837#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1837#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1838 : ((encode x).extractLsb' 21 11 == 1838#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1838#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1839 : ((encode x).extractLsb' 21 11 == 1839#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1839#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_22_10_917 : ((encode x).extractLsb' 22 10 == 917#10) = false := by
    exact rejectMaskedSlice (lo := 22) (hi := 31) (bit := 24) (917#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_22_10_918 : ((encode x).extractLsb' 22 10 == 918#10) = false := by
    exact rejectMaskedSlice (lo := 22) (hi := 31) (bit := 23) (918#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg25, ArmFull.Functions.__DecodeA64_SVE__seg26, slice_13_1, slice_13_3,
    slice_14_1, slice_15_1, slice_23_2, slice_23_9,
    reject_21_11_1569, reject_21_11_1570, reject_21_11_1571, reject_21_11_1573,
    reject_21_11_1574, reject_21_11_1575, reject_21_11_1577, reject_21_11_1578,
    reject_21_11_1579, reject_21_11_1580, reject_21_11_1581, reject_21_11_1582,
    reject_21_11_1583, reject_21_11_1828, reject_21_11_1829, reject_21_11_1830,
    reject_21_11_1831, reject_21_11_1832, reject_21_11_1833, reject_21_11_1834,
    reject_21_11_1835, reject_21_11_1836, reject_21_11_1837, reject_21_11_1838,
    reject_21_11_1839, reject_22_10_917, reject_22_10_918, Sail.BitVec.castWidth_eq,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true,
    Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    pure_bind, and_self, eq_self]

public theorem binding (x : Fields) :
    Binding (encode x) 2148 (decodeBody x) := by
  constructor
  intro real _ pc s ready
  rw [route real pc (encode x) (sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide))]
  have slice_13_1 : (encode x).extractLsb' 13 1 = 1#1 := by
    exact sliceOfMask (lo := 13) (len := 1) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_15_1 : (encode x).extractLsb' 15 1 = 1#1 := by
    exact sliceOfMask (lo := 15) (len := 1) (encode_mask x) (by decide)
  have slice_20_1 : (encode x).extractLsb' 20 1 = 0#1 := by
    exact sliceOfMask (lo := 20) (len := 1) (encode_mask x) (by decide)
  have slice_23_2 : (encode x).extractLsb' 23 2 = 0#2 := by
    exact sliceOfMask (lo := 23) (len := 2) (encode_mask x) (by decide)
  have slice_23_9 : (encode x).extractLsb' 23 9 = 456#9 := by
    exact sliceOfMask (lo := 23) (len := 9) (encode_mask x) (by decide)
  have reject_21_11_1828 : ((encode x).extractLsb' 21 11 == 1828#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1828#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1829 : ((encode x).extractLsb' 21 11 == 1829#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1829#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1830 : ((encode x).extractLsb' 21 11 == 1830#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1830#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1831 : ((encode x).extractLsb' 21 11 == 1831#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1831#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1832 : ((encode x).extractLsb' 21 11 == 1832#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1832#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1833 : ((encode x).extractLsb' 21 11 == 1833#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1833#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1834 : ((encode x).extractLsb' 21 11 == 1834#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1834#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1835 : ((encode x).extractLsb' 21 11 == 1835#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 24) (1835#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1836 : ((encode x).extractLsb' 21 11 == 1836#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1836#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1837 : ((encode x).extractLsb' 21 11 == 1837#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1837#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_1838 : ((encode x).extractLsb' 21 11 == 1838#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 23) (1838#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  rw [ArmFull.Functions.__DecodeA64_SVE]
  simp (config := {decide := true}) only [
    pass0 real x pc, pass5 real x pc, pass10 real x pc, pass15 real x pc,
    pass20 real x pc, pass25 real x pc, ArmFull.Functions.__DecodeA64_SVE__seg27, decodeBody,
    slice_13_1, slice_13_3, slice_15_1, slice_20_1,
    slice_23_2, slice_23_9, reject_21_11_1828, reject_21_11_1829,
    reject_21_11_1830, reject_21_11_1831, reject_21_11_1832, reject_21_11_1833,
    reject_21_11_1834, reject_21_11_1835, reject_21_11_1836, reject_21_11_1837,
    reject_21_11_1838, field_size, field_imm4, field_pg,
    field_rn, field_zt, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, Sail.BitVec.slice,
    BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
    Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure_bind,
    pure, EStateM.pure, EStateM.bind, bind,
    PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals first | rfl | cases decode_ST1B_Z_P_BI__ 0#2 x.size x.imm4 x.pg x.rn x.zt _ <;> rfl

end IsaWitness.Std.Forms.Sve.St1bBi
