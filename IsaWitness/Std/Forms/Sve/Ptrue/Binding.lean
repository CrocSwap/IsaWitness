-- SPDX-License-Identifier: Apache-2.0
-- Generated from ArmFull decoder guards by lane-a3 D366/gen.py.
module
public import IsaWitness.Std.Forms.Sve.Ptrue.Encode
import all IsaWitness.Std.Forms.Sve.Ptrue.Encode
import all IsaWitness.Std.Forms.Sve.Ptrue.Fields
public import IsaWitness.Std.Forms.Sve.Route

namespace IsaWitness.Std.Forms.Sve.Ptrue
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
  have slice_4_1 : (encode x).extractLsb' 4 1 = 0#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_10_1 : (encode x).extractLsb' 10 1 = 0#1 := by
    exact sliceOfMask (lo := 10) (len := 1) (encode_mask x) (by decide)
  have slice_10_2 : (encode x).extractLsb' 10 2 = 0#2 := by
    exact sliceOfMask (lo := 10) (len := 2) (encode_mask x) (by decide)
  have slice_10_6 : (encode x).extractLsb' 10 6 = 56#6 := by
    exact sliceOfMask (lo := 10) (len := 6) (encode_mask x) (by decide)
  have slice_10_12 : (encode x).extractLsb' 10 12 = 1592#12 := by
    exact sliceOfMask (lo := 10) (len := 12) (encode_mask x) (by decide)
  have slice_11_1 : (encode x).extractLsb' 11 1 = 0#1 := by
    exact sliceOfMask (lo := 11) (len := 1) (encode_mask x) (by decide)
  have slice_11_5 : (encode x).extractLsb' 11 5 = 28#5 := by
    exact sliceOfMask (lo := 11) (len := 5) (encode_mask x) (by decide)
  have slice_12_1 : (encode x).extractLsb' 12 1 = 0#1 := by
    exact sliceOfMask (lo := 12) (len := 1) (encode_mask x) (by decide)
  have slice_12_4 : (encode x).extractLsb' 12 4 = 14#4 := by
    exact sliceOfMask (lo := 12) (len := 4) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_13_4 : (encode x).extractLsb' 13 4 = 7#4 := by
    exact sliceOfMask (lo := 13) (len := 4) (encode_mask x) (by decide)
  have slice_13_9 : (encode x).extractLsb' 13 9 = 199#9 := by
    exact sliceOfMask (lo := 13) (len := 9) (encode_mask x) (by decide)
  have slice_14_8 : (encode x).extractLsb' 14 8 = 99#8 := by
    exact sliceOfMask (lo := 14) (len := 8) (encode_mask x) (by decide)
  have slice_15_1 : (encode x).extractLsb' 15 1 = 1#1 := by
    exact sliceOfMask (lo := 15) (len := 1) (encode_mask x) (by decide)
  have slice_16_5 : (encode x).extractLsb' 16 5 = 24#5 := by
    exact sliceOfMask (lo := 16) (len := 5) (encode_mask x) (by decide)
  have slice_17_5 : (encode x).extractLsb' 17 5 = 12#5 := by
    exact sliceOfMask (lo := 17) (len := 5) (encode_mask x) (by decide)
  have slice_19_3 : (encode x).extractLsb' 19 3 = 3#3 := by
    exact sliceOfMask (lo := 19) (len := 3) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 0#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 37#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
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
    exact rejectMaskedSlice (lo := 19) (hi := 31) (bit := 30) (3235#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_33 : ((encode x).extractLsb' 21 11 == 33#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (33#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_35 : ((encode x).extractLsb' 21 11 == 35#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (35#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_37 : ((encode x).extractLsb' 21 11 == 37#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (37#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_39 : ((encode x).extractLsb' 21 11 == 39#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (39#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_801 : ((encode x).extractLsb' 21 11 == 801#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (801#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_803 : ((encode x).extractLsb' 21 11 == 803#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (803#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_805 : ((encode x).extractLsb' 21 11 == 805#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (805#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_807 : ((encode x).extractLsb' 21 11 == 807#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (807#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_808 : ((encode x).extractLsb' 21 11 == 808#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 30) (808#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_809 : ((encode x).extractLsb' 21 11 == 809#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (809#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_23_9_9 : ((encode x).extractLsb' 23 9 == 9#9) = false := by
    exact rejectMaskedSlice (lo := 23) (hi := 31) (bit := 24) (9#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_23_9_200 : ((encode x).extractLsb' 23 9 == 200#9) = false := by
    exact rejectMaskedSlice (lo := 23) (hi := 31) (bit := 24) (200#9)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg0, ArmFull.Functions.__DecodeA64_SVE__seg1, ArmFull.Functions.__DecodeA64_SVE__seg2, ArmFull.Functions.__DecodeA64_SVE__seg3,
    ArmFull.Functions.__DecodeA64_SVE__seg4, slice_4_1, slice_10_1, slice_10_2,
    slice_10_6, slice_10_12, slice_11_1, slice_11_5,
    slice_12_1, slice_12_4, slice_13_3, slice_13_4,
    slice_13_9, slice_14_8, slice_15_1, slice_16_5,
    slice_17_5, slice_19_3, slice_21_1, slice_24_8,
    reject_13_19_204885, reject_13_19_205893, reject_13_19_205901, reject_13_19_205909,
    reject_13_19_206421, reject_13_19_206429, reject_13_19_206852, reject_13_19_206860,
    reject_13_19_206868, reject_13_19_206884, reject_13_19_206892, reject_13_19_206900,
    reject_13_19_206908, reject_13_19_206933, reject_13_19_207509, reject_13_19_207517,
    reject_13_19_207525, reject_13_19_207533, reject_13_19_207541, reject_13_19_207549,
    reject_13_19_207573, reject_13_19_207581, reject_13_19_207589, reject_13_19_207597,
    reject_13_19_207605, reject_13_19_207613, reject_13_19_207941, reject_13_19_207949,
    reject_13_19_207957, reject_13_19_208037, reject_13_19_208045, reject_13_19_208101,
    reject_13_19_208109, reject_13_19_208453, reject_13_19_208461, reject_13_19_208469,
    reject_13_19_208477, reject_13_19_208517, reject_13_19_208525, reject_13_19_208549,
    reject_13_19_208557, reject_13_19_208565, reject_13_19_208573, reject_13_19_208581,
    reject_13_19_208589, reject_13_19_208613, reject_13_19_208621, reject_13_19_208629,
    reject_13_19_208637, reject_19_13_3235, reject_21_11_33, reject_21_11_35,
    reject_21_11_37, reject_21_11_39, reject_21_11_801, reject_21_11_803,
    reject_21_11_805, reject_21_11_807, reject_21_11_808, reject_21_11_809,
    reject_23_9_9, reject_23_9_200, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb,
    BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, Sail.BitVec.slice,
    BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
    Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure_bind,
    and_self, eq_self]

private theorem pass5 (real : Type) [SailReal real] (x : Fields) (pc : Int) :
    ArmFull.Functions.__DecodeA64_SVE__seg5 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg6 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg7 pc (encode x) = pure true ∧
    ArmFull.Functions.__DecodeA64_SVE__seg8 pc (encode x) = pure true := by
  have slice_4_1 : (encode x).extractLsb' 4 1 = 0#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_10_1 : (encode x).extractLsb' 10 1 = 0#1 := by
    exact sliceOfMask (lo := 10) (len := 1) (encode_mask x) (by decide)
  have slice_10_6 : (encode x).extractLsb' 10 6 = 56#6 := by
    exact sliceOfMask (lo := 10) (len := 6) (encode_mask x) (by decide)
  have slice_10_12 : (encode x).extractLsb' 10 12 = 1592#12 := by
    exact sliceOfMask (lo := 10) (len := 12) (encode_mask x) (by decide)
  have slice_13_1 : (encode x).extractLsb' 13 1 = 1#1 := by
    exact sliceOfMask (lo := 13) (len := 1) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_13_9 : (encode x).extractLsb' 13 9 = 199#9 := by
    exact sliceOfMask (lo := 13) (len := 9) (encode_mask x) (by decide)
  have slice_14_2 : (encode x).extractLsb' 14 2 = 3#2 := by
    exact sliceOfMask (lo := 14) (len := 2) (encode_mask x) (by decide)
  have slice_14_8 : (encode x).extractLsb' 14 8 = 99#8 := by
    exact sliceOfMask (lo := 14) (len := 8) (encode_mask x) (by decide)
  have slice_16_5 : (encode x).extractLsb' 16 5 = 24#5 := by
    exact sliceOfMask (lo := 16) (len := 5) (encode_mask x) (by decide)
  have slice_17_5 : (encode x).extractLsb' 17 5 = 12#5 := by
    exact sliceOfMask (lo := 17) (len := 5) (encode_mask x) (by decide)
  have slice_20_2 : (encode x).extractLsb' 20 2 = 1#2 := by
    exact sliceOfMask (lo := 20) (len := 2) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 0#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 37#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_0_5_16 : ((encode x).extractLsb' 0 5 == 16#5) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 4) (bit := 4) (16#5)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_32 : ((encode x).extractLsb' 9 7 == 32#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 13) (32#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_34 : ((encode x).extractLsb' 9 7 == 34#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 10) (34#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_36 : ((encode x).extractLsb' 9 7 == 36#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 11) (36#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_38 : ((encode x).extractLsb' 9 7 == 38#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 10) (38#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_40 : ((encode x).extractLsb' 9 7 == 40#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 12) (40#7)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_7_42 : ((encode x).extractLsb' 9 7 == 42#7) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 15) (bit := 10) (42#7)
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
  have reject_9_13_6688 : ((encode x).extractLsb' 9 13 == 6688#13) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 21) (bit := 13) (6688#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_67631 : ((encode x).extractLsb' 10 22 == 67631#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 10) (67631#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_320 : ((encode x).extractLsb' 18 14 == 320#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 19) (320#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_336 : ((encode x).extractLsb' 18 14 == 336#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 19) (336#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_352 : ((encode x).extractLsb' 18 14 == 352#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 19) (352#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_18_14_368 : ((encode x).extractLsb' 18 14 == 368#14) = false := by
    exact rejectMaskedSlice (lo := 18) (hi := 31) (bit := 19) (368#14)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_66 : ((encode x).extractLsb' 20 12 == 66#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (66#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_67 : ((encode x).extractLsb' 20 12 == 67#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 21) (67#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_70 : ((encode x).extractLsb' 20 12 == 70#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (70#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_71 : ((encode x).extractLsb' 20 12 == 71#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 21) (71#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_74 : ((encode x).extractLsb' 20 12 == 74#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (74#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_75 : ((encode x).extractLsb' 20 12 == 75#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 21) (75#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_78 : ((encode x).extractLsb' 20 12 == 78#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 20) (78#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_79 : ((encode x).extractLsb' 20 12 == 79#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 21) (79#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_45 : ((encode x).extractLsb' 21 11 == 45#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (45#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  simp (config := {decide := true}) only [
    ArmFull.Functions.__DecodeA64_SVE__seg5, ArmFull.Functions.__DecodeA64_SVE__seg6, ArmFull.Functions.__DecodeA64_SVE__seg7, ArmFull.Functions.__DecodeA64_SVE__seg8,
    slice_4_1, slice_10_1, slice_10_6, slice_10_12,
    slice_13_1, slice_13_3, slice_13_9, slice_14_2,
    slice_14_8, slice_16_5, slice_17_5, slice_20_2,
    slice_21_1, slice_24_8, reject_0_5_16, reject_9_7_32,
    reject_9_7_34, reject_9_7_36, reject_9_7_38, reject_9_7_40,
    reject_9_7_42, reject_9_13_5184, reject_9_13_5188, reject_9_13_5190,
    reject_9_13_5312, reject_9_13_5316, reject_9_13_5318, reject_9_13_5440,
    reject_9_13_5444, reject_9_13_5446, reject_9_13_5568, reject_9_13_5572,
    reject_9_13_5574, reject_9_13_5696, reject_9_13_5700, reject_9_13_5824,
    reject_9_13_5828, reject_9_13_6688, reject_10_22_67631, reject_18_14_320,
    reject_18_14_336, reject_18_14_352, reject_18_14_368, reject_20_12_66,
    reject_20_12_67, reject_20_12_70, reject_20_12_71, reject_20_12_74,
    reject_20_12_75, reject_20_12_78, reject_20_12_79, reject_21_11_45,
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub,
    Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    ↓reduceDIte, pure_bind, and_self, eq_self]

public theorem binding (x : Fields) :
    Binding (encode x) 1456 (decodeBody x) := by
  constructor
  intro real _ pc s ready
  rw [route real pc (encode x) (sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide))]
  have rejectWord_623677440 : (encode x == 623677440#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have h := encode_mask x
    rw [e] at h
    contradiction
  have slice_4_1 : (encode x).extractLsb' 4 1 = 0#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_10_6 : (encode x).extractLsb' 10 6 = 56#6 := by
    exact sliceOfMask (lo := 10) (len := 6) (encode_mask x) (by decide)
  have slice_10_12 : (encode x).extractLsb' 10 12 = 1592#12 := by
    exact sliceOfMask (lo := 10) (len := 12) (encode_mask x) (by decide)
  have slice_13_3 : (encode x).extractLsb' 13 3 = 7#3 := by
    exact sliceOfMask (lo := 13) (len := 3) (encode_mask x) (by decide)
  have slice_13_9 : (encode x).extractLsb' 13 9 = 199#9 := by
    exact sliceOfMask (lo := 13) (len := 9) (encode_mask x) (by decide)
  have slice_16_1 : (encode x).extractLsb' 16 1 = 0#1 := by
    exact sliceOfMask (lo := 16) (len := 1) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 0#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 37#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have reject_9_23_170016 : ((encode x).extractLsb' 9 23 == 170016#23) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 31) (bit := 13) (170016#23)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_9_23_170144 : ((encode x).extractLsb' 9 23 == 170144#23) = false := by
    exact rejectMaskedSlice (lo := 9) (hi := 31) (bit := 13) (170144#23)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_41 : ((encode x).extractLsb' 21 11 == 41#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (41#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_43 : ((encode x).extractLsb' 21 11 == 43#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (43#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_21_11_45 : ((encode x).extractLsb' 21 11 == 45#11) = false := by
    exact rejectMaskedSlice (lo := 21) (hi := 31) (bit := 21) (45#11)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  rw [ArmFull.Functions.__DecodeA64_SVE]
  simp (config := {decide := true}) only [
    pass0 real x pc, pass5 real x pc, ArmFull.Functions.__DecodeA64_SVE__seg9, decodeBody,
    rejectWord_623677440, slice_4_1, slice_10_6, slice_10_12,
    slice_13_3, slice_13_9, slice_16_1, slice_21_1,
    slice_24_8, reject_9_23_170016, reject_9_23_170144, reject_21_11_41,
    reject_21_11_43, reject_21_11_45, field_size, field_pattern,
    field_pd, Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Nat.reduceSub, Nat.reduceAdd, Sail.BitVec.slice, BitVec.ofBool,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, ↓reduceDIte, pure_bind, pure,
    EStateM.pure, EStateM.bind, bind, PreSail.readReg_apply,
    PreSail.writeReg_apply, ready]
  all_goals first | rfl | cases decode_PTRUE_P_S__ x.size 0#1 x.pattern x.pd _ <;> rfl

end IsaWitness.Std.Forms.Sve.Ptrue
