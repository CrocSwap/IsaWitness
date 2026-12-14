/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Controls
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Cycle Cycle.Proof UserView Exception
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem lateGpr {va : BitVec 64} {a : AccessDescriptor} {r : Regs} {z : State}
    (trace : SveAbortTrace va a r z) :
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = r._PC ∧ z.regs.gpr = r.gpr :=
  ⟨(abortSaved trace).1, (trapBanks (.inr ⟨va, a, trace⟩)).1⟩

theorem lateEndGpr {s f x z final : State} {c : Translate.Cfg}
    {acc a : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {see : Int} {va : BitVec 64}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (trace : SveAbortTrace va a (Register.SEE.set see x.regs) z)
    (idle : Register.SPESampleInFlight.get z.regs = false)
    (done : userEnd z = .ok () final) :
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
    final.regs.gpr = s.regs.gpr := by
  obtain ⟨_, pc, gpr, _⟩ := fetchView H reach
  obtain ⟨saved, kept⟩ := lateGpr trace
  obtain ⟨bank, level, last, _⟩ := endControls idle done
  rw [bank, level, last]
  exact ⟨saved.trans pc, kept.trans gpr⟩

end IsaWitness.Std.SveV1
