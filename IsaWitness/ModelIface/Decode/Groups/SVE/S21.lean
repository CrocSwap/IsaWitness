/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.SimdRouting

@[expose] public section

/-! Scratch probe: SVE segment 21 as a route table (D776). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.Groups.SVE.S21

def routes : List Route :=
  [
    ⟨.both (.slice 22 10 529#10) (.slice 13 3 7#3), 1886⟩,
    ⟨.both (.slice 22 10 531#10) (.slice 13 3 4#3), 1887⟩,
    ⟨.both (.slice 22 10 531#10) (.slice 13 3 5#3), 1888⟩,
    ⟨.both (.slice 22 10 531#10) (.slice 13 3 6#3), 1889⟩,
    ⟨.both (.slice 22 10 531#10) (.slice 13 3 7#3), 1890⟩,
    ⟨.both (.slice 22 10 533#10) (.slice 13 3 4#3), 1891⟩,
    ⟨.both (.slice 22 10 533#10) (.slice 13 3 5#3), 1892⟩,
    ⟨.both (.slice 22 10 533#10) (.slice 13 3 6#3), 1893⟩,
    ⟨.both (.slice 22 10 533#10) (.slice 13 3 7#3), 1894⟩,
    ⟨.both (.slice 22 10 535#10) (.slice 13 3 4#3), 1895⟩,
    ⟨.both (.slice 22 10 535#10) (.slice 13 3 5#3), 1896⟩,
    ⟨.both (.slice 22 10 535#10) (.slice 13 3 6#3), 1897⟩,
    ⟨.both (.slice 22 10 535#10) (.slice 13 3 7#3), 1898⟩,
    ⟨.both (.slice 21 11 1312#11) (.slice 13 3 2#3), 1899⟩,
    ⟨.both (.slice 21 11 1313#11) (.slice 13 3 2#3), 1900⟩,
    ⟨.both (.slice 21 11 1314#11) (.slice 13 3 2#3), 1901⟩,
    ⟨.both (.slice 21 11 1315#11) (.slice 13 3 2#3), 1902⟩,
    ⟨.both (.slice 21 11 1316#11) (.slice 13 3 2#3), 1903⟩,
    ⟨.both (.slice 21 11 1317#11) (.slice 13 3 2#3), 1904⟩,
    ⟨.both (.slice 21 11 1318#11) (.slice 13 3 2#3), 1905⟩,
    ⟨.both (.slice 21 11 1319#11) (.slice 13 3 2#3), 1906⟩,
    ⟨.both (.slice 21 11 1320#11) (.slice 13 3 2#3), 1907⟩,
    ⟨.both (.slice 21 11 1321#11) (.slice 13 3 2#3), 1908⟩,
    ⟨.both (.slice 21 11 1322#11) (.slice 13 3 2#3), 1909⟩,
    ⟨.both (.slice 21 11 1323#11) (.slice 13 3 2#3), 1910⟩,
    ⟨.both (.slice 21 11 1324#11) (.slice 13 3 2#3), 1911⟩,
    ⟨.both (.slice 21 11 1325#11) (.slice 13 3 2#3), 1912⟩,
    ⟨.both (.slice 21 11 1326#11) (.slice 13 3 2#3), 1913⟩,
    ⟨.both (.slice 21 11 1327#11) (.slice 13 3 2#3), 1914⟩,
    ⟨.both (.slice 21 11 1320#11) (.slice 13 3 4#3), 1915⟩,
    ⟨.both (.slice 21 11 1324#11) (.slice 13 3 4#3), 1916⟩,
    ⟨.both (.slice 21 11 1312#11) (.slice 13 3 3#3), 1917⟩,
    ⟨.both (.slice 21 11 1313#11) (.slice 13 3 3#3), 1918⟩,
    ⟨.both (.slice 21 11 1314#11) (.slice 13 3 3#3), 1919⟩,
    ⟨.both (.slice 21 11 1315#11) (.slice 13 3 3#3), 1920⟩,
    ⟨.both (.slice 21 11 1316#11) (.slice 13 3 3#3), 1921⟩,
    ⟨.both (.slice 21 11 1317#11) (.slice 13 3 3#3), 1922⟩,
    ⟨.both (.slice 21 11 1318#11) (.slice 13 3 3#3), 1923⟩,
    ⟨.both (.slice 21 11 1319#11) (.slice 13 3 3#3), 1924⟩,
    ⟨.both (.slice 21 11 1320#11) (.slice 13 3 3#3), 1925⟩,
    ⟨.both (.slice 21 11 1321#11) (.slice 13 3 3#3), 1926⟩,
    ⟨.both (.slice 21 11 1322#11) (.slice 13 3 3#3), 1927⟩,
    ⟨.both (.slice 21 11 1323#11) (.slice 13 3 3#3), 1928⟩,
    ⟨.both (.slice 21 11 1324#11) (.slice 13 3 3#3), 1929⟩
  ]

noncomputable def actions (pc : Int) (w : BitVec 32) : List (SailM Unit) :=
  [
    (decode_LD1RB_Z_P_BI_U64 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RSW_Z_P_BI_S64 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RH_Z_P_BI_U16 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RH_Z_P_BI_U32 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RH_Z_P_BI_U64 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RSH_Z_P_BI_S64 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RSH_Z_P_BI_S32 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RW_Z_P_BI_U32 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RW_Z_P_BI_U64 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RSB_Z_P_BI_S64 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RSB_Z_P_BI_S32 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RSB_Z_P_BI_S16 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1RD_Z_P_BI_U64 (fld w 23 2) (fld w 16 6) (fld w 13 2) (fld w 10 3) (fld w 5 5) (fld w
        0 5)),
    (decode_LD1B_Z_P_BR_U8 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1B_Z_P_BR_U16 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1B_Z_P_BR_U32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1B_Z_P_BR_U64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SW_Z_P_BR_S64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_BR_U16 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_BR_U32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1H_Z_P_BR_U64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BR_S64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SH_Z_P_BR_S32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BR_U32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BR_U64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SB_Z_P_BR_S64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SB_Z_P_BR_S32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1SB_Z_P_BR_S16 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1D_Z_P_BR_U64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1W_Z_P_BR_U128 (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LD1D_Z_P_BR_U128 (fld w 23 2) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1B_Z_P_BR_U8 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1B_Z_P_BR_U16 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1B_Z_P_BR_U32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1B_Z_P_BR_U64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SW_Z_P_BR_S64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_BR_U16 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_BR_U32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1H_Z_P_BR_U64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_BR_S64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SH_Z_P_BR_S32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1W_Z_P_BR_U32 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1W_Z_P_BR_U64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5)),
    (decode_LDFF1SB_Z_P_BR_S64 (fld w 21 4) (fld w 16 5) (fld w 10 3) (fld w 5 5) (fld w 0 5))
  ]

noncomputable def entries (pc : Int) (word : BitVec 32) : List Arm :=
  routes.zipWith (fun r a => ⟨r, a⟩) (actions pc word)

theorem entries_routes (pc : Int) (word : BitVec 32) :
    (entries pc word).map Arm.route = routes := by
  rfl

theorem exactSegment (pc : Int) (word : BitVec 32) :
    __DecodeA64_SVE__seg21 pc word = runSegment word (entries pc word) := by
  unfold __DecodeA64_SVE__seg21 entries routes actions
  simp (config := {decide := true}) only [List.zipWith, runSegment, fld, Guard.test,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq, Nat.reduceSub,
        Nat.reduceAdd,
    singletonSlice, BitVec.extractLsb'_eq_self, Bool.and_assoc, Bool.or_assoc] <;> rfl

end IsaWitness.ModelIface.Decode.Groups.SVE.S21
