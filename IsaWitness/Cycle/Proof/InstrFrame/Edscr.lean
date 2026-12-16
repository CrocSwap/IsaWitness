/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.PartMid
/-!
# EDSCR fields across the cycle prefix (reviewer-2 MED-1 on D1716; M1a P4)

`EDSCR` is a `CycleAmbient` location, so the location-level frame (`InstrFrame.Reach`) does not
carry it. The prefix's only `EDSCR` writer, `prefixRegFn`, writes `PipeAdv` (bit 25) and copies
`MDCCSR_EL0`'s TXfull/RXfull into bits 30:29 (`edscrB`). So every `EDSCR` field below bit 25
(`STATUS` 5:0, `HDE` 14, `TDA` 21, ...) and every `sys32 ._EDSCR` atom over those bits keeps its
value.
-/
@[expose] public section
namespace IsaWitness.Std.Cycle.InstrFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Cycle.Proof.S3V2 (prefixRegFn)
set_option autoImplicit false

/-- `prefixRegFn` keeps every `EDSCR` bit range below `PipeAdv` (bit 25). -/
theorem prefix_edscr_low (r : Regs) {lo w : Nat} (h : lo + w ≤ 25) :
    ((prefixRegFn r).bank_BitVec_32 ._EDSCR).extractLsb' lo w =
      (r.bank_BitVec_32 ._EDSCR).extractLsb' lo w := by
  have e : (prefixRegFn r).bank_BitVec_32 ._EDSCR =
      (~~~((BitVec.allOnes 1).zeroExtend 32 <<< 25) &&&
        ((~~~((BitVec.allOnes 2).zeroExtend 32 <<< 29) &&& r.bank_BitVec_32 ._EDSCR) |||
          ((BitVec.slice (r.bank_BitVec_64 .MDCCSR_EL0) 29 2).zeroExtend 32 <<< 29))) |||
        ((1#1).zeroExtend 32 <<< 25) := rfl
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  have h1 : lo + i < 32 := by omega
  have h2 : ¬ 25 ≤ lo + i := by omega
  have h3 : ¬ 29 ≤ lo + i := by omega
  have h4 : lo + i < 25 := by omega
  have h5 : lo + i < 29 := by omega
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, h1, h4, h5,
    decide_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.not_false, Bool.not_true, Bool.and_true]

/-- Every `sys32 ._EDSCR` atom over bits below 25 reads the same after the prefix. -/
theorem prefix_edscr_atom (r : Regs) {lo w : Nat} (v : BitVec w) (h : lo + w ≤ 25) :
    (Atom.sys32 ._EDSCR lo w v).holds (prefixRegFn r) = (Atom.sys32 ._EDSCR lo w v).holds r := by
  simp only [Atom.holds, prefix_edscr_low r h]

end IsaWitness.Std.Cycle.InstrFrame
end
