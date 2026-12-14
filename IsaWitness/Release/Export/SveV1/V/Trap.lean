/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Trap
public import IsaWitness.Chip.Export.SveV1.V.Entry

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Exception
set_option autoImplicit false

/-- Both gate paths and the data-abort hook preserve the pre-fault register bank. -/
theorem trapBanks {r : Regs} {z : State}
    (trap : SveGateReceipt r z ∨ ∃ va a, SveAbortTrace va a r z) :
    z.regs.gpr = r.gpr ∧ z.regs.SP_EL0 = r.SP_EL0 := by
  obtain ⟨_, _, same, receipt⟩ := trapEntry trap
  rw [← same]
  exact entryBanks receipt

theorem trapControls {r : Regs} {z : State}
    (trap : SveGateReceipt r z ∨ ∃ va a, SveAbortTrace va a r z) :
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = r._PC ∧
    z.regs.PSTATE.N = r.PSTATE.N ∧ z.regs.PSTATE.Z = r.PSTATE.Z ∧
    z.regs.PSTATE.C = r.PSTATE.C ∧ z.regs.PSTATE.V = r.PSTATE.V := by
  obtain ⟨_, _, same, receipt⟩ := trapEntry trap
  have h := entryFlags receipt
  rw [same] at h
  exact h

theorem abortSaved {va : BitVec 64} {a : AccessDescriptor} {r : Regs} {z : State}
    (trace : SveAbortTrace va a r z) :
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = r._PC ∧
    z.regs.PSTATE.N = r.PSTATE.N ∧ z.regs.PSTATE.Z = r.PSTATE.Z ∧
    z.regs.PSTATE.C = r.PSTATE.C ∧ z.regs.PSTATE.V = r.PSTATE.V :=
  trapControls (.inr ⟨va, a, trace⟩)

end IsaWitness.Std.SveV1
