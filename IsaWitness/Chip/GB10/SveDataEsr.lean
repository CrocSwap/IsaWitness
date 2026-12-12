/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.EntryEsrClass
public import IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The data abort receipt from EL0 fixes EC and copies bit 6 of the
actual syndrome into the banked ESR at the level entered. -/
public theorem sve_data_esr {el : BitVec 2} {rec : ExceptionRecord} {pc : BitVec 64} {s t : State}
    (receipt : Iesb.Receipt Iesb.entrySub el rec pc 0 s t)
    (levels : el = EL1 ∨ el = EL2) (user : Debug.UserCtx s)
    (latch : ThisInstrA64 s.regs) (kind : rec.exceptype = .Exception_DataAbort) :
    ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
    (Release.Boundary.entryEsr t).getLsbD 6 = rec.syndrome.getLsbD 6 := by
  have reported : reports rec = true := by simp only [reports,kind]; rfl
  obtain ⟨target,ec⟩ := entryEsr_class_of_receipt receipt levels user latch.not_t16
    (ec := 0x24) (by rw [kind]; rfl) (by rw [kind]; rfl) reported
  refine ⟨ec,?_⟩
  have bank : Release.Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) := by
    unfold Release.Boundary.entryEsr
    rcases levels with rfl | rfl <;> simp [target, esrOf, EL1, EL2]
  obtain ⟨q,_,_,_,_,_,_,report,_⟩ := receipt
  rw [bank,report reported]
  simp only [esrValue, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    show 6 < 64 by decide, show 6 < 25 by decide, decide_true, Bool.true_and, ite_true]

end IsaWitness.Chip.GB10
