-- SPDX-License-Identifier: Apache-2.0
-- CNTB binding generated from the CNTD dispatch slices.
module
public import IsaWitness.Std.Kit.RangedBtiStep
import all IsaWitness.Std.Kit.RangedBtiStep
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.Sve.Cntb.Encode
import IsaWitness.Std.Forms.Sve.Route
import all IsaWitness.Std.Forms.Sve.Cntb.Encode

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Cntb
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem binding (x : Fields) :
    Binding (encode x) 1346 (decode_CNTB_R_S__ 0#2 x.imm4 x.pattern x.rd) := by
  constructor
  intro real _ pc s ready
  rw [route real pc (encode x) (sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide))]
  have slice_10_1 : (encode x).extractLsb' 10 1 = 0#1 := by
    exact sliceOfMask (lo := 10) (len := 1) (encode_mask x) (by decide)
  have slice_10_2 : (encode x).extractLsb' 10 2 = 0#2 := by
    exact sliceOfMask (lo := 10) (len := 2) (encode_mask x) (by decide)
  have slice_10_6 : (encode x).extractLsb' 10 6 = 56#6 := by
    exact sliceOfMask (lo := 10) (len := 6) (encode_mask x) (by decide)
  have slice_11_5 : (encode x).extractLsb' 11 5 = 28#5 := by
    exact sliceOfMask (lo := 11) (len := 5) (encode_mask x) (by decide)
  have slice_12_4 : (encode x).extractLsb' 12 4 = 14#4 := by
    exact sliceOfMask (lo := 12) (len := 4) (encode_mask x) (by decide)
  have slice_13_1 : (encode x).extractLsb' 13 1 = 1#1 := by
    exact sliceOfMask (lo := 13) (len := 1) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_15_1 : (encode x).extractLsb' 15 1 = 1#1 := by
    exact sliceOfMask (lo := 15) (len := 1) (encode_mask x) (by decide)
  have slice_20_12 : (encode x).extractLsb' 20 12 = 66#12 := by
    exact sliceOfMask (lo := 20) (len := 12) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 1#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_21_11 : (encode x).extractLsb' 21 11 = 33#11 := by
    exact sliceOfMask (lo := 21) (len := 11) (encode_mask x) (by decide)
  have slice_22_2 : (encode x).extractLsb' 22 2 = 0#2 := by
    exact sliceOfMask (lo := 22) (len := 2) (encode_mask x) (by decide)
  have slice_23_9 : (encode x).extractLsb' 23 9 = 8#9 := by
    exact sliceOfMask (lo := 23) (len := 9) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 4#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_13_4_5 : ((encode x).extractLsb' 13 4 == 5#4) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 16) (bit := 14) (5#4)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5184 : ((encode x).extractLsb' 9 13 == 5184#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5184#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5188 : ((encode x).extractLsb' 9 13 == 5188#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5188#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5190 : ((encode x).extractLsb' 9 13 == 5190#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 10) (5190#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5312 : ((encode x).extractLsb' 9 13 == 5312#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5312#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5316 : ((encode x).extractLsb' 9 13 == 5316#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5316#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5318 : ((encode x).extractLsb' 9 13 == 5318#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 10) (5318#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5440 : ((encode x).extractLsb' 9 13 == 5440#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5440#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5444 : ((encode x).extractLsb' 9 13 == 5444#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5444#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5446 : ((encode x).extractLsb' 9 13 == 5446#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 10) (5446#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5568 : ((encode x).extractLsb' 9 13 == 5568#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5568#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5572 : ((encode x).extractLsb' 9 13 == 5572#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5572#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5574 : ((encode x).extractLsb' 9 13 == 5574#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 10) (5574#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5696 : ((encode x).extractLsb' 9 13 == 5696#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5696#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5700 : ((encode x).extractLsb' 9 13 == 5700#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5700#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5824 : ((encode x).extractLsb' 9 13 == 5824#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (5824#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5828 : ((encode x).extractLsb' 9 13 == 5828#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5828#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_908 : ((encode x).extractLsb' 10 12 == 908#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 12) (908#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_972 : ((encode x).extractLsb' 10 12 == 972#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 12) (972#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_12_2094 : ((encode x).extractLsb' 10 12 == 2094#12) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 21) (bit := 11) (2094#12)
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
  have reject_17_5_0 : ((encode x).extractLsb' 17 5 == 0#5) = false := by
    exact rejectMaskedSlice (lo := 17) (hi := 21) (bit := 21) (0#5)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_19_3_2 : ((encode x).extractLsb' 19 3 == 2#3) = false := by
    exact rejectMaskedSlice (lo := 19) (hi := 21) (bit := 20) (2#3)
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
  have reject_19_13_3235 : ((encode x).extractLsb' 19 13 == 3235#13) = false := by
    exact rejectMaskedSlice (lo := 19) (hi := 31) (bit := 20) (3235#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  rw [ArmFull.Functions.__DecodeA64_SVE]
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg0,
    ArmFull.Functions.__DecodeA64_SVE__seg1,
    ArmFull.Functions.__DecodeA64_SVE__seg2,
    ArmFull.Functions.__DecodeA64_SVE__seg3,
    ArmFull.Functions.__DecodeA64_SVE__seg4,
    ArmFull.Functions.__DecodeA64_SVE__seg5,
    ArmFull.Functions.__DecodeA64_SVE__seg6,
    ArmFull.Functions.__DecodeA64_SVE__seg7,
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_10_1, slice_10_2, slice_10_6, slice_11_5, slice_12_4, slice_13_1, slice_13_3, slice_15_1, slice_20_12, slice_21_1, slice_21_11, slice_22_2, slice_23_9, slice_24_8, reject_13_4_5, reject_9_13_5184, reject_9_13_5188, reject_9_13_5190, reject_9_13_5312, reject_9_13_5316, reject_9_13_5318, reject_9_13_5440, reject_9_13_5444, reject_9_13_5446, reject_9_13_5568, reject_9_13_5572, reject_9_13_5574, reject_9_13_5696, reject_9_13_5700, reject_9_13_5824, reject_9_13_5828, reject_10_12_908, reject_10_12_972, reject_10_12_2094, reject_13_9_0, reject_13_9_1, reject_13_9_4, reject_13_9_5, reject_13_9_8, reject_13_9_12, reject_13_9_13, reject_13_9_20, reject_13_9_21, reject_13_9_24, reject_13_9_28, reject_13_9_29, reject_13_9_33, reject_13_9_36, reject_13_9_37, reject_13_9_41, reject_13_9_44, reject_13_9_49, reject_13_9_52, reject_13_9_53, reject_13_9_57, reject_13_9_60, reject_13_9_61, reject_13_9_64, reject_13_9_68, reject_13_9_72, reject_13_9_76, reject_13_9_80, reject_13_9_84, reject_13_9_88, reject_13_9_96, reject_13_9_100, reject_13_9_101, reject_13_9_104, reject_13_9_108, reject_13_9_109, reject_13_9_128, reject_13_9_129, reject_13_9_132, reject_13_9_133, reject_13_9_137, reject_13_9_140, reject_13_9_144, reject_13_9_145, reject_13_9_152, reject_13_9_153, reject_13_9_156, reject_13_9_160, reject_13_9_164, reject_13_9_165, reject_13_9_168, reject_13_9_172, reject_13_9_173, reject_13_9_176, reject_13_9_180, reject_13_9_181, reject_13_9_184, reject_13_9_188, reject_13_9_189, reject_13_9_192, reject_13_9_193, reject_13_9_196, reject_13_9_200, reject_13_9_204, reject_13_9_208, reject_13_9_212, reject_13_9_216, reject_13_9_220, reject_13_9_228, reject_13_9_236, reject_13_9_244, reject_13_9_252, reject_13_9_326, reject_13_9_334, reject_13_9_342, reject_13_9_350, reject_13_9_390, reject_17_5_0, reject_19_3_2, reject_13_19_204885, reject_13_19_205893, reject_13_19_205901, reject_13_19_205909, reject_13_19_206421, reject_13_19_206429, reject_13_19_206852, reject_13_19_206860, reject_13_19_206868, reject_13_19_206884, reject_13_19_206892, reject_13_19_206900, reject_13_19_206908, reject_13_19_206933, reject_13_19_207509, reject_13_19_207517, reject_13_19_207525, reject_13_19_207533, reject_13_19_207541, reject_13_19_207549, reject_13_19_207573, reject_13_19_207581, reject_13_19_207589, reject_13_19_207597, reject_13_19_207605, reject_13_19_207613, reject_13_19_207941, reject_13_19_207949, reject_13_19_207957, reject_13_19_208037, reject_13_19_208045, reject_13_19_208101, reject_13_19_208109, reject_13_19_208453, reject_13_19_208461, reject_13_19_208469, reject_13_19_208477, reject_13_19_208517, reject_13_19_208525, reject_13_19_208549, reject_13_19_208557, reject_13_19_208565, reject_13_19_208573, reject_13_19_208581, reject_13_19_208589, reject_13_19_208613, reject_13_19_208621, reject_13_19_208629, reject_13_19_208637, reject_19_13_3235, field_imm4, field_pattern, field_rd,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals first | rfl | cases decode_CNTB_R_S__ 0#2 x.imm4 x.pattern x.rd _ <;> rfl

end IsaWitness.Std.Forms.Sve.Cntb
end
