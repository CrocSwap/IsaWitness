/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Core.Banks

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Whether `EDSCR.STATUS` (bits [5:0]) encodes a non-halted PE state (1 or 2). -/
def edscrNonHalted (v : BitVec 32) : Bool :=
  (_get_EDSCR_Type_STATUS v == 0b000001#6) || (_get_EDSCR_Type_STATUS v == 0b000010#6)

/-- `WalkRegsEq` minus full `_EDSCR` equality, keeping `EDSCR.HDE` (bit 14) and
`edscrNonHalted` (bits [5:0] ∈ {1, 2}) equal — the exact `_EDSCR` facts read by the EL0 walk. -/
def WalkRegsEqHDE (r1 r2 : Regs) : Prop :=
  WalkRegsEq r1 (Register._EDSCR.set (Register._EDSCR.get r1) r2) ∧
  _get_EDSCR_Type_HDE (Register._EDSCR.get r1) = _get_EDSCR_Type_HDE (Register._EDSCR.get r2) ∧
  edscrNonHalted (Register._EDSCR.get r1) = edscrNonHalted (Register._EDSCR.get r2)

/-- Two states agree on everything except possibly non-`HDE` bits of `Register._EDSCR`. -/
def EdscrHdeEq (s1 s2 : State) : Prop :=
  s2 = { s1 with regs := Register._EDSCR.set (Register._EDSCR.get s2.regs) s1.regs } ∧
  _get_EDSCR_Type_HDE (Register._EDSCR.get s1.regs) =
    _get_EDSCR_Type_HDE (Register._EDSCR.get s2.regs) ∧
  edscrNonHalted (Register._EDSCR.get s1.regs) =
    edscrNonHalted (Register._EDSCR.get s2.regs)

/-- `m` is invariant under arbitrary changes to non-`HDE` bits of `Register._EDSCR` on `scope`. -/
structure EdscrHdeIndepOn (scope : State → Prop) {α : Type} (m : SailM α) : Prop where
  run : ∀ s1 s2 a t1, scope s1 → EdscrHdeEq s1 s2 → m s1 = .ok a t1 →
    ∃ t2, m s2 = .ok a t2 ∧ EdscrHdeEq t1 t2

abbrev EdscrHdeIndep {α : Type} (m : SailM α) : Prop :=
  EdscrHdeIndepOn (fun _ => True) m

def EdscrHdeIndepE {ε α : Type} (m : SailME ε α) : Prop :=
  EdscrHdeIndep (ExceptT.run m)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
