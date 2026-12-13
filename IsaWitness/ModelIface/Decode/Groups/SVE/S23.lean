/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 23 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S23

def routes : List Route :=
  [
    ⟨.both (.slice 20 12 2652#12) (.slice 13 3 5#3), 1974⟩,
    ⟨.both (.slice 20 12 2654#12) (.slice 13 3 5#3), 1975⟩,
    ⟨.both (.slice 20 12 2625#12) (.slice 13 3 5#3), 1976⟩,
    ⟨.both (.slice 20 12 2627#12) (.slice 13 3 5#3), 1977⟩,
    ⟨.both (.slice 20 12 2629#12) (.slice 13 3 5#3), 1978⟩,
    ⟨.both (.slice 20 12 2631#12) (.slice 13 3 5#3), 1979⟩,
    ⟨.both (.slice 20 12 2633#12) (.slice 13 3 5#3), 1980⟩,
    ⟨.both (.slice 20 12 2635#12) (.slice 13 3 5#3), 1981⟩,
    ⟨.both (.slice 20 12 2637#12) (.slice 13 3 5#3), 1982⟩,
    ⟨.both (.slice 20 12 2639#12) (.slice 13 3 5#3), 1983⟩,
    ⟨.both (.slice 20 12 2641#12) (.slice 13 3 5#3), 1984⟩,
    ⟨.both (.slice 20 12 2643#12) (.slice 13 3 5#3), 1985⟩,
    ⟨.both (.slice 20 12 2645#12) (.slice 13 3 5#3), 1986⟩,
    ⟨.both (.slice 20 12 2647#12) (.slice 13 3 5#3), 1987⟩,
    ⟨.both (.slice 20 12 2649#12) (.slice 13 3 5#3), 1988⟩,
    ⟨.both (.slice 20 12 2651#12) (.slice 13 3 5#3), 1989⟩,
    ⟨.both (.slice 20 12 2653#12) (.slice 13 3 5#3), 1990⟩,
    ⟨.both (.slice 20 12 2655#12) (.slice 13 3 5#3), 1991⟩,
    ⟨.both (.slice 20 12 2641#12) (.slice 13 3 1#3), 1992⟩,
    ⟨.both (.slice 20 12 2649#12) (.slice 13 3 1#3), 1993⟩,
    ⟨.both (.slice 20 12 2624#12) (.slice 13 3 7#3), 1994⟩,
    ⟨.both (.slice 20 12 2632#12) (.slice 13 3 7#3), 1995⟩,
    ⟨.both (.slice 20 12 2640#12) (.slice 13 3 7#3), 1996⟩,
    ⟨.both (.slice 20 12 2648#12) (.slice 13 3 7#3), 1997⟩,
    ⟨.both (.slice 20 12 2626#12) (.slice 13 3 7#3), 1998⟩,
    ⟨.both (.slice 20 12 2634#12) (.slice 13 3 7#3), 1999⟩,
    ⟨.both (.slice 20 12 2642#12) (.slice 13 3 7#3), 2000⟩,
    ⟨.both (.slice 20 12 2650#12) (.slice 13 3 7#3), 2001⟩,
    ⟨.both (.slice 20 12 2628#12) (.slice 13 3 7#3), 2002⟩,
    ⟨.both (.slice 20 12 2636#12) (.slice 13 3 7#3), 2003⟩,
    ⟨.both (.slice 20 12 2644#12) (.slice 13 3 7#3), 2004⟩,
    ⟨.both (.slice 20 12 2652#12) (.slice 13 3 7#3), 2005⟩,
    ⟨.both (.slice 20 12 2630#12) (.slice 13 3 7#3), 2006⟩,
    ⟨.both (.slice 20 12 2638#12) (.slice 13 3 7#3), 2007⟩,
    ⟨.both (.slice 20 12 2646#12) (.slice 13 3 7#3), 2008⟩,
    ⟨.both (.slice 20 12 2654#12) (.slice 13 3 7#3), 2009⟩,
    ⟨.both (.slice 20 12 2633#12) (.slice 13 3 7#3), 2010⟩,
    ⟨.both (.slice 20 12 2641#12) (.slice 13 3 7#3), 2011⟩,
    ⟨.both (.slice 20 12 2649#12) (.slice 13 3 7#3), 2012⟩,
    ⟨.both (.slice 20 12 2624#12) (.slice 13 3 1#3), 2013⟩,
    ⟨.both (.slice 20 12 2632#12) (.slice 13 3 1#3), 2014⟩,
    ⟨.both (.slice 20 12 2640#12) (.slice 13 3 1#3), 2015⟩,
    ⟨.both (.slice 20 12 2648#12) (.slice 13 3 1#3), 2016⟩,
    ⟨.both (.slice 20 12 2626#12) (.slice 13 3 1#3), 2017⟩,
    ⟨.both (.slice 20 12 2634#12) (.slice 13 3 1#3), 2018⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_LD1SB_Z_P_BI_S16 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1D_Z_P_BI_U64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1B_Z_P_BI_U8 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1B_Z_P_BI_U16 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1B_Z_P_BI_U32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1B_Z_P_BI_U64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1SW_Z_P_BI_S64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1H_Z_P_BI_U16 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1H_Z_P_BI_U32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1H_Z_P_BI_U64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1SH_Z_P_BI_S64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1SH_Z_P_BI_S32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1W_Z_P_BI_U32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1W_Z_P_BI_U64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1SB_Z_P_BI_S64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1SB_Z_P_BI_S32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1SB_Z_P_BI_S16 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNF1D_Z_P_BI_U64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BI_U128 (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1D_Z_P_BI_U128 (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNT1B_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LDNT1H_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LDNT1W_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LDNT1D_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LD2B_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD2H_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD2W_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD2D_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3B_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3H_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3W_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3D_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4B_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4H_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4W_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4D_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD2Q_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3Q_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4Q_Z_P_BI_Contiguous (fld w 23 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1RQB_Z_P_BI_U8 (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RQH_Z_P_BI_U16 (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RQW_Z_P_BI_U32 (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RQD_Z_P_BI_U64 (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1ROB_Z_P_BI_U8 (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1ROH_Z_P_BI_U16 (fld w 23 2) (fld w 21 2) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w
        0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg23 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg23 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S23
