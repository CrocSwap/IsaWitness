/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 22 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S22

def routes : List Route :=
  [
    ⟨.both (.slice 21 11 1325#11) (.slice 13 3 3#3), 1930⟩,
    ⟨.both (.slice 21 11 1326#11) (.slice 13 3 3#3), 1931⟩,
    ⟨.both (.slice 21 11 1327#11) (.slice 13 3 3#3), 1932⟩,
    ⟨.both (.slice 21 11 1312#11) (.slice 13 3 6#3), 1933⟩,
    ⟨.both (.slice 21 11 1316#11) (.slice 13 3 6#3), 1934⟩,
    ⟨.both (.slice 21 11 1320#11) (.slice 13 3 6#3), 1935⟩,
    ⟨.both (.slice 21 11 1324#11) (.slice 13 3 6#3), 1936⟩,
    ⟨.both (.slice 21 11 1313#11) (.slice 13 3 6#3), 1937⟩,
    ⟨.both (.slice 21 11 1317#11) (.slice 13 3 6#3), 1938⟩,
    ⟨.both (.slice 21 11 1321#11) (.slice 13 3 6#3), 1939⟩,
    ⟨.both (.slice 21 11 1325#11) (.slice 13 3 6#3), 1940⟩,
    ⟨.both (.slice 21 11 1314#11) (.slice 13 3 6#3), 1941⟩,
    ⟨.both (.slice 21 11 1318#11) (.slice 13 3 6#3), 1942⟩,
    ⟨.both (.slice 21 11 1322#11) (.slice 13 3 6#3), 1943⟩,
    ⟨.both (.slice 21 11 1326#11) (.slice 13 3 6#3), 1944⟩,
    ⟨.both (.slice 21 11 1315#11) (.slice 13 3 6#3), 1945⟩,
    ⟨.both (.slice 21 11 1319#11) (.slice 13 3 6#3), 1946⟩,
    ⟨.both (.slice 21 11 1323#11) (.slice 13 3 6#3), 1947⟩,
    ⟨.both (.slice 21 11 1327#11) (.slice 13 3 6#3), 1948⟩,
    ⟨.both (.slice 21 11 1317#11) (.slice 13 3 4#3), 1949⟩,
    ⟨.both (.slice 21 11 1321#11) (.slice 13 3 4#3), 1950⟩,
    ⟨.both (.slice 21 11 1325#11) (.slice 13 3 4#3), 1951⟩,
    ⟨.both (.slice 21 11 1312#11) (.slice 13 3 0#3), 1952⟩,
    ⟨.both (.slice 21 11 1316#11) (.slice 13 3 0#3), 1953⟩,
    ⟨.both (.slice 21 11 1320#11) (.slice 13 3 0#3), 1954⟩,
    ⟨.both (.slice 21 11 1324#11) (.slice 13 3 0#3), 1955⟩,
    ⟨.both (.slice 21 11 1313#11) (.slice 13 3 0#3), 1956⟩,
    ⟨.both (.slice 21 11 1317#11) (.slice 13 3 0#3), 1957⟩,
    ⟨.both (.slice 21 11 1321#11) (.slice 13 3 0#3), 1958⟩,
    ⟨.both (.slice 21 11 1325#11) (.slice 13 3 0#3), 1959⟩,
    ⟨.both (.slice 20 12 2624#12) (.slice 13 3 5#3), 1960⟩,
    ⟨.both (.slice 20 12 2626#12) (.slice 13 3 5#3), 1961⟩,
    ⟨.both (.slice 20 12 2628#12) (.slice 13 3 5#3), 1962⟩,
    ⟨.both (.slice 20 12 2630#12) (.slice 13 3 5#3), 1963⟩,
    ⟨.both (.slice 20 12 2632#12) (.slice 13 3 5#3), 1964⟩,
    ⟨.both (.slice 20 12 2634#12) (.slice 13 3 5#3), 1965⟩,
    ⟨.both (.slice 20 12 2636#12) (.slice 13 3 5#3), 1966⟩,
    ⟨.both (.slice 20 12 2638#12) (.slice 13 3 5#3), 1967⟩,
    ⟨.both (.slice 20 12 2640#12) (.slice 13 3 5#3), 1968⟩,
    ⟨.both (.slice 20 12 2642#12) (.slice 13 3 5#3), 1969⟩,
    ⟨.both (.slice 20 12 2644#12) (.slice 13 3 5#3), 1970⟩,
    ⟨.both (.slice 20 12 2646#12) (.slice 13 3 5#3), 1971⟩,
    ⟨.both (.slice 20 12 2648#12) (.slice 13 3 5#3), 1972⟩,
    ⟨.both (.slice 20 12 2650#12) (.slice 13 3 5#3), 1973⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_LDFF1SB_Z_P_BR_S32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SB_Z_P_BR_S16 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1D_Z_P_BR_U64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDNT1B_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LDNT1H_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LDNT1W_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LDNT1D_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0
        5)),
    (decode_LD2B_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD2H_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD2W_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD2D_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3B_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3H_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3W_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3D_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4B_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4H_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4W_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4D_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD2Q_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD3Q_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD4Q_Z_P_BR_Contiguous (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1RQB_Z_P_BR_Contiguous (fld w 23 2) (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1RQH_Z_P_BR_Contiguous (fld w 23 2) (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1RQW_Z_P_BR_Contiguous (fld w 23 2) (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1RQD_Z_P_BR_Contiguous (fld w 23 2) (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1ROB_Z_P_BR_Contiguous (fld w 23 2) (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1ROH_Z_P_BR_Contiguous (fld w 23 2) (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1ROW_Z_P_BR_Contiguous (fld w 23 2) (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1ROD_Z_P_BR_Contiguous (fld w 23 2) (fld w 21 2) (fld w 16 5) (fld w 10 3) (fld w 5
        5) (fld w 0 5)),
    (decode_LD1B_Z_P_BI_U8 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1B_Z_P_BI_U16 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1B_Z_P_BI_U32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1B_Z_P_BI_U64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SW_Z_P_BI_S64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_BI_U16 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_BI_U32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_BI_U64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BI_S64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BI_S32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BI_U32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BI_U64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SB_Z_P_BI_S64 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SB_Z_P_BI_S32 (fld w 21 4) (fld w 16 4) (fld w 10 3) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg22 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg22 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S22
