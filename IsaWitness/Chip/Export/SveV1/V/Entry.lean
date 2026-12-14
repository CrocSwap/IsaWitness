/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Iesb

namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Exception
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

private def keepsBank : Loc → Bool
  | .gpr _ | .field .SP_EL0 => false
  | _ => true

private theorem banks (fp : Footprint) (a b : Regs)
    (valid : fp.all keepsBank = true) (restore : fp.restore a b = a) :
    (b.gpr, b.SP_EL0) = (a.gpr, a.SP_EL0) := by
  induction fp generalizing b with
  | nil => exact congrArg (fun r : Regs => (r.gpr, r.SP_EL0)) restore
  | cons l ls ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp valid
    have step : ((l.copy a b).gpr, (l.copy a b).SP_EL0) = (b.gpr, b.SP_EL0) := by
      cases l with
      | gpr i => cases head
      | field f => cases f <;> first | rfl | cases head
      | _ => rfl
    exact step.symm.trans (ih (l.copy a b) tail restore)

variable {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int} {s t : State}

/-- Synchronous entry preserves the unbanked integer registers and the EL0 stack. -/
public theorem entryBanks (receipt : Iesb.Receipt Iesb.entrySub el rec ret off s t) :
    t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 := by
  obtain ⟨_, _, _, _, _, _, _, _, restore, _⟩ := receipt
  exact Prod.mk.inj (banks _ _ _ rfl restore)

/-- The extra HCR_EL2 write allowed at interrupt entry changes neither bank. -/
public theorem interruptBanks (receipt : Iesb.Receipt
    { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
    el rec ret off s t) :
    t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 := by
  obtain ⟨_, _, _, _, _, _, _, _, restore, _⟩ := receipt
  exact Prod.mk.inj (banks _ _ _ rfl restore)

public theorem entryFlags {sub : SubFootprints}
    (receipt : Iesb.Receipt sub el rec ret off s t) :
    t.regs.bank_BitVec_64 (elrOf el) = ret ∧
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨_, _, _, addr, _, ps, _⟩ := receipt
  rw [ps]
  exact ⟨addr, rfl, rfl, rfl, rfl⟩

end IsaWitness.Std.SveV1
