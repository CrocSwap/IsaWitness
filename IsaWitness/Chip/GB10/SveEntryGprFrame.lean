/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Defs.EntryFps
import all IsaWitness.Std.Arch.Exception.Defs.SveRestore
import all IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Chip.GB10
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

variable {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int} {s t : State}
private def keepsBank : Loc → Bool
  | .gpr _ => false
  | _ => true

private theorem restored_gpr (fp : Footprint) (a b : Regs)
    (valid : fp.all keepsBank = true) (restore : fp.restore a b = a) :
    b.gpr = a.gpr := by
  induction fp generalizing b with
  | nil => exact congrArg Regs.gpr restore
  | cons l ls ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
    have step : (l.copy a b).gpr = b.gpr := by
      cases l with
      | gpr i => cases head
      | field f => cases f <;> rfl
      | _ => rfl
    exact step.symm.trans (ih (l.copy a b) tail restore)


/-- Restoring the exception entry footprint never replaces the GPR bank. -/
public theorem sve_entry_gpr (receipt : Iesb.Receipt Iesb.entrySub el rec ret off s t) :
    t.regs.gpr = s.regs.gpr := by
  obtain ⟨_,_,_,_,_,_,_,_,restore,_⟩ := receipt
  exact restored_gpr _ _ _ rfl restore

/-- Interrupt entry may additionally write HCR_EL2. -/
public theorem sve_interrupt_gpr (receipt : Iesb.Receipt
    { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
    el rec ret off s t) : t.regs.gpr = s.regs.gpr := by
  obtain ⟨_,_,_,_,_,_,_,_,restore,_⟩ := receipt
  exact restored_gpr _ _ _ rfl restore

end IsaWitness.Chip.GB10
