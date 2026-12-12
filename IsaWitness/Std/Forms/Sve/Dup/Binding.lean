-- SPDX-License-Identifier: Apache-2.0
-- Generated from ArmFull decoder guards by lane-a3 D366/gen.py.
module
public import IsaWitness.Std.Forms.Sve.Dup.Encode
import all IsaWitness.Std.Forms.Sve.Dup.Encode
import all IsaWitness.Std.Forms.Sve.Dup.Fields
public import IsaWitness.Std.Forms.Sve.Route

namespace IsaWitness.Std.Forms.Sve.Dup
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
  have slice_10_1 : (encode x).extractLsb' 10 1 = 0#1 := by
    exact sliceOfMask (lo := 10) (len := 1) (encode_mask x) (by decide)
  have slice_10_2 : (encode x).extractLsb' 10 2 = 2#2 := by
    exact sliceOfMask (lo := 10) (len := 2) (encode_mask x) (by decide)
  have slice_10_6 : (encode x).extractLsb' 10 6 = 14#6 := by
    exact sliceOfMask (lo := 10) (len := 6) (encode_mask x) (by decide)
  have slice_10_12 : (encode x).extractLsb' 10 12 = 2062#12 := by
    exact sliceOfMask (lo := 10) (len := 12) (encode_mask x) (by decide)
  have slice_11_1 : (encode x).extractLsb' 11 1 = 1#1 := by
    exact sliceOfMask (lo := 11) (len := 1) (encode_mask x) (by decide)
  have slice_11_5 : (encode x).extractLsb' 11 5 = 7#5 := by
    exact sliceOfMask (lo := 11) (len := 5) (encode_mask x) (by decide)
  have slice_12_1 : (encode x).extractLsb' 12 1 = 1#1 := by
    exact sliceOfMask (lo := 12) (len := 1) (encode_mask x) (by decide)
  have slice_12_4 : (encode x).extractLsb' 12 4 = 3#4 := by
    exact sliceOfMask (lo := 12) (len := 4) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 1#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_13_4 : (encode x).extractLsb' 13 4 = 1#4 := by
    exact sliceOfMask (lo := 13) (len := 4) (encode_mask x) (by decide)
  have slice_13_9 : (encode x).extractLsb' 13 9 = 257#9 := by
    exact sliceOfMask (lo := 13) (len := 9) (encode_mask x) (by decide)
  have slice_14_8 : (encode x).extractLsb' 14 8 = 128#8 := by
    exact sliceOfMask (lo := 14) (len := 8) (encode_mask x) (by decide)
  have slice_15_1 : (encode x).extractLsb' 15 1 = 0#1 := by
    exact sliceOfMask (lo := 15) (len := 1) (encode_mask x) (by decide)
  have slice_16_5 : (encode x).extractLsb' 16 5 = 0#5 := by
    exact sliceOfMask (lo := 16) (len := 5) (encode_mask x) (by decide)
  have slice_17_5 : (encode x).extractLsb' 17 5 = 16#5 := by
    exact sliceOfMask (lo := 17) (len := 5) (encode_mask x) (by decide)
  have slice_19_3 : (encode x).extractLsb' 19 3 = 4#3 := by
    exact sliceOfMask (lo := 19) (len := 3) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 1#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 5#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_13_19_204885 : ((encode x).extractLsb' 13 19 == 204885#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (204885#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_205893 : ((encode x).extractLsb' 13 19 == 205893#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (205893#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_205901 : ((encode x).extractLsb' 13 19 == 205901#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (205901#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_205909 : ((encode x).extractLsb' 13 19 == 205909#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (205909#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206421 : ((encode x).extractLsb' 13 19 == 206421#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206421#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_206429 : ((encode x).extractLsb' 13 19 == 206429#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206429#19)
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
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (206933#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207509 : ((encode x).extractLsb' 13 19 == 207509#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207509#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207517 : ((encode x).extractLsb' 13 19 == 207517#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207517#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207525 : ((encode x).extractLsb' 13 19 == 207525#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207525#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207533 : ((encode x).extractLsb' 13 19 == 207533#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207533#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207541 : ((encode x).extractLsb' 13 19 == 207541#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207541#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207549 : ((encode x).extractLsb' 13 19 == 207549#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207549#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207573 : ((encode x).extractLsb' 13 19 == 207573#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207573#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207581 : ((encode x).extractLsb' 13 19 == 207581#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207581#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207589 : ((encode x).extractLsb' 13 19 == 207589#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207589#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207597 : ((encode x).extractLsb' 13 19 == 207597#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207597#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207605 : ((encode x).extractLsb' 13 19 == 207605#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207605#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207613 : ((encode x).extractLsb' 13 19 == 207613#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207613#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207941 : ((encode x).extractLsb' 13 19 == 207941#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207941#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207949 : ((encode x).extractLsb' 13 19 == 207949#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207949#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_207957 : ((encode x).extractLsb' 13 19 == 207957#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (207957#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208037 : ((encode x).extractLsb' 13 19 == 208037#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208037#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208045 : ((encode x).extractLsb' 13 19 == 208045#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208045#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208101 : ((encode x).extractLsb' 13 19 == 208101#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208101#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208109 : ((encode x).extractLsb' 13 19 == 208109#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208109#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208453 : ((encode x).extractLsb' 13 19 == 208453#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208453#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208461 : ((encode x).extractLsb' 13 19 == 208461#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208461#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208469 : ((encode x).extractLsb' 13 19 == 208469#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208469#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208477 : ((encode x).extractLsb' 13 19 == 208477#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208477#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208517 : ((encode x).extractLsb' 13 19 == 208517#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208517#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208525 : ((encode x).extractLsb' 13 19 == 208525#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208525#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208549 : ((encode x).extractLsb' 13 19 == 208549#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208549#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208557 : ((encode x).extractLsb' 13 19 == 208557#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208557#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208565 : ((encode x).extractLsb' 13 19 == 208565#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208565#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208573 : ((encode x).extractLsb' 13 19 == 208573#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208573#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208581 : ((encode x).extractLsb' 13 19 == 208581#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208581#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208589 : ((encode x).extractLsb' 13 19 == 208589#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208589#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208613 : ((encode x).extractLsb' 13 19 == 208613#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208613#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208621 : ((encode x).extractLsb' 13 19 == 208621#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208621#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208629 : ((encode x).extractLsb' 13 19 == 208629#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208629#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_13_19_208637 : ((encode x).extractLsb' 13 19 == 208637#19) = false := by
    exact rejectMaskedSlice (lo := 13) (hi := 31) (bit := 15) (208637#19)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_19_13_3235 : ((encode x).extractLsb' 19 13 == 3235#13) = false := by
    exact rejectMaskedSlice (lo := 19) (hi := 31) (bit := 19) (3235#13)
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
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 29) (809#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_23_9_9 : ((encode x).extractLsb' 23 9 == 9#9) = false := by
    exact rejectMaskedSlice (lo := 23) (hi := 31) (bit := 24) (9#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_23_9_200 : ((encode x).extractLsb' 23 9 == 200#9) = false := by
    exact rejectMaskedSlice (lo := 23) (hi := 31) (bit := 24) (200#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg0, ArmFull.Functions.__DecodeA64_SVE__seg1, ArmFull.Functions.__DecodeA64_SVE__seg2, ArmFull.Functions.__DecodeA64_SVE__seg3,
    ArmFull.Functions.__DecodeA64_SVE__seg4, slice_10_1, slice_10_2, slice_10_6,
    slice_10_12, slice_11_1, slice_11_5, slice_12_1,
    slice_12_4, slice_13_3, slice_13_4, slice_13_9,
    slice_14_8, slice_15_1, slice_16_5, slice_17_5,
    slice_19_3, slice_21_1, slice_24_8, reject_13_19_204885,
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
    reject_19_13_3235, reject_21_11_33, reject_21_11_35, reject_21_11_37,
    reject_21_11_39, reject_21_11_801, reject_21_11_803, reject_21_11_805,
    reject_21_11_807, reject_21_11_808, reject_21_11_809, reject_23_9_9,
    reject_23_9_200, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Nat.reduceSub, Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, ↓reduceDIte, pure_bind, and_self,
    eq_self]

private theorem pass5 (real : Type) [SailReal real] (x : Fields) (pc : Int) :
    ArmFull.Functions.__DecodeA64_SVE__seg5 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg6 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg7 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg8 pc (encode x) = pure true := by
  have slice_10_1 : (encode x).extractLsb' 10 1 = 0#1 := by
    exact sliceOfMask (lo := 10) (len := 1) (encode_mask x) (by decide)
  have slice_10_6 : (encode x).extractLsb' 10 6 = 14#6 := by
    exact sliceOfMask (lo := 10) (len := 6) (encode_mask x) (by decide)
  have slice_10_12 : (encode x).extractLsb' 10 12 = 2062#12 := by
    exact sliceOfMask (lo := 10) (len := 12) (encode_mask x) (by decide)
  have slice_13_1 : (encode x).extractLsb' 13 1 = 1#1 := by
    exact sliceOfMask (lo := 13) (len := 1) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 1#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_13_9 : (encode x).extractLsb' 13 9 = 257#9 := by
    exact sliceOfMask (lo := 13) (len := 9) (encode_mask x) (by decide)
  have slice_14_2 : (encode x).extractLsb' 14 2 = 0#2 := by
    exact sliceOfMask (lo := 14) (len := 2) (encode_mask x) (by decide)
  have slice_14_8 : (encode x).extractLsb' 14 8 = 128#8 := by
    exact sliceOfMask (lo := 14) (len := 8) (encode_mask x) (by decide)
  have slice_16_5 : (encode x).extractLsb' 16 5 = 0#5 := by
    exact sliceOfMask (lo := 16) (len := 5) (encode_mask x) (by decide)
  have slice_17_5 : (encode x).extractLsb' 17 5 = 16#5 := by
    exact sliceOfMask (lo := 17) (len := 5) (encode_mask x) (by decide)
  have slice_20_2 : (encode x).extractLsb' 20 2 = 2#2 := by
    exact sliceOfMask (lo := 20) (len := 2) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 1#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 5#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_9_7_32 : ((encode x).extractLsb' 9 7 == 32#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 11) (32#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_34 : ((encode x).extractLsb' 9 7 == 34#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 10) (34#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_36 : ((encode x).extractLsb' 9 7 == 36#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 12) (36#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_38 : ((encode x).extractLsb' 9 7 == 38#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 10) (38#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_40 : ((encode x).extractLsb' 9 7 == 40#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 11) (40#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_42 : ((encode x).extractLsb' 9 7 == 42#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 10) (42#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5184 : ((encode x).extractLsb' 9 13 == 5184#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5184#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5188 : ((encode x).extractLsb' 9 13 == 5188#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 12) (5188#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5190 : ((encode x).extractLsb' 9 13 == 5190#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 10) (5190#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5312 : ((encode x).extractLsb' 9 13 == 5312#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5312#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5316 : ((encode x).extractLsb' 9 13 == 5316#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 12) (5316#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5318 : ((encode x).extractLsb' 9 13 == 5318#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 10) (5318#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5440 : ((encode x).extractLsb' 9 13 == 5440#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5440#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5444 : ((encode x).extractLsb' 9 13 == 5444#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 12) (5444#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5446 : ((encode x).extractLsb' 9 13 == 5446#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 10) (5446#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5568 : ((encode x).extractLsb' 9 13 == 5568#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5568#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5572 : ((encode x).extractLsb' 9 13 == 5572#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 12) (5572#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5574 : ((encode x).extractLsb' 9 13 == 5574#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 10) (5574#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5696 : ((encode x).extractLsb' 9 13 == 5696#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5696#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5700 : ((encode x).extractLsb' 9 13 == 5700#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 12) (5700#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5824 : ((encode x).extractLsb' 9 13 == 5824#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (5824#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_5828 : ((encode x).extractLsb' 9 13 == 5828#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 12) (5828#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_13_6688 : ((encode x).extractLsb' 9 13 == 6688#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 11) (6688#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_67631 : ((encode x).extractLsb' 10 22 == 67631#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 10) (67631#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_320 : ((encode x).extractLsb' 18 14 == 320#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 21) (320#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_336 : ((encode x).extractLsb' 18 14 == 336#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 21) (336#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_352 : ((encode x).extractLsb' 18 14 == 352#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 21) (352#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_368 : ((encode x).extractLsb' 18 14 == 368#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 21) (368#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_66 : ((encode x).extractLsb' 20 12 == 66#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (66#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_67 : ((encode x).extractLsb' 20 12 == 67#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (67#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_70 : ((encode x).extractLsb' 20 12 == 70#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (70#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_71 : ((encode x).extractLsb' 20 12 == 71#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (71#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_74 : ((encode x).extractLsb' 20 12 == 74#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (74#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_75 : ((encode x).extractLsb' 20 12 == 75#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (75#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_78 : ((encode x).extractLsb' 20 12 == 78#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (78#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_79 : ((encode x).extractLsb' 20 12 == 79#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (79#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_23_9_75 : ((encode x).extractLsb' 23 9 == 75#9) = false := by
    exact rejectMaskedSlice (lo := 23) (hi := 31) (bit := 29) (75#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg5, ArmFull.Functions.__DecodeA64_SVE__seg6, ArmFull.Functions.__DecodeA64_SVE__seg7, ArmFull.Functions.__DecodeA64_SVE__seg8,
    slice_10_1, slice_10_6, slice_10_12, slice_13_1,
    slice_13_3, slice_13_9, slice_14_2, slice_14_8,
    slice_16_5, slice_17_5, slice_20_2, slice_21_1,
    slice_24_8, reject_9_7_32, reject_9_7_34, reject_9_7_36,
    reject_9_7_38, reject_9_7_40, reject_9_7_42, reject_9_13_5184,
    reject_9_13_5188, reject_9_13_5190, reject_9_13_5312, reject_9_13_5316,
    reject_9_13_5318, reject_9_13_5440, reject_9_13_5444, reject_9_13_5446,
    reject_9_13_5568, reject_9_13_5572, reject_9_13_5574, reject_9_13_5696,
    reject_9_13_5700, reject_9_13_5824, reject_9_13_5828, reject_9_13_6688,
    reject_10_22_67631, reject_18_14_320, reject_18_14_336, reject_18_14_352,
    reject_18_14_368, reject_20_12_66, reject_20_12_67, reject_20_12_70,
    reject_20_12_71, reject_20_12_74, reject_20_12_75, reject_20_12_78,
    reject_20_12_79, reject_23_9_75, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, Sail.BitVec.slice,
    BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
    Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure_bind,
    and_self, eq_self]

public theorem binding (x : Fields) :
    Binding (encode x) 1441 (decodeBody x) := by
  constructor
  intro real _ pc s ready
  rw [route real pc (encode x) (sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide))]
  have slice_10_6 : (encode x).extractLsb' 10 6 = 14#6 := by
    exact sliceOfMask (lo := 10) (len := 6) (encode_mask x) (by decide)
  have slice_10_12 : (encode x).extractLsb' 10 12 = 2062#12 := by
    exact sliceOfMask (lo := 10) (len := 12) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 1#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_13_9 : (encode x).extractLsb' 13 9 = 257#9 := by
    exact sliceOfMask (lo := 13) (len := 9) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 1#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 5#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  rw [ArmFull.Functions.__DecodeA64_SVE]
  simp (config := {decide := true}) only [
    pass0 real x pc, pass5 real x pc, ArmFull.Functions.__DecodeA64_SVE__seg9, decodeBody,
    slice_10_6, slice_10_12, slice_13_3, slice_13_9,
    slice_21_1, slice_24_8, field_size, field_rn,
    field_zd, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Nat.reduceSub, Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, ↓reduceDIte, pure_bind, pure,
    EStateM.pure, EStateM.bind, bind, PreSail.readReg_apply,
    PreSail.writeReg_apply, ready]
  all_goals first | rfl | cases decode_DUP_Z_R__ x.size x.rn x.zd _ <;> rfl

end IsaWitness.Std.Forms.Sve.Dup
