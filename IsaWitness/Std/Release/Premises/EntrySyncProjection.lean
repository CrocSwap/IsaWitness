/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Std.Kit.UserView
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import IsaWitness.Std.Kit.Tools.ProjectionFrame

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

/-- At a handling level the projection reads the saved return address, regardless of the live PC. -/
private def savedView (s : State) :=
  (s.regs.SP_EL0, s.regs.gpr, s.regs._Z, s.regs.FPCR, s.regs.FPSR, s.regs.bank_BitVec_64)

source_projection_frame savedView_core : (userEndCore : SailM Unit) using savedView

theorem projRegs_of_syncEnd {s t : State} (h : SyncEnd s t)
    (ready : CycleEpilogueReady s) (hel : s.regs.PSTATE.EL ≠ 0#2) :
    projRegs t = projRegs s := by
  have ht := h.2.1.elPreserved
  have he := h.1
  obtain ⟨idle, step⟩ := (cycleEpilogueReady_iff s).1 ready
  obtain ⟨v, u, core, frame⟩ := userEndCore_run s
  cases v
  have hkeep := savedView_core s
  simp only [core, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] at hkeep
  rw [userEnd_eq_core] at he
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool) u = .ok u.regs.ShouldAdvanceSS u := rfl
  simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle, core, read] at he
  have htu : t.regs = u.regs := by
    split at he
    · rename_i enabled
      have flag : u.regs.ShouldAdvanceSS = s.regs.ShouldAdvanceSS := congrArg Prod.fst frame
      have config : CycleEndRouting u = CycleEndRouting s := congrArg Prod.snd frame
      have atEnd : CycleEndRouting u := config.symm ▸ step (flag.symm.trans enabled)
      obtain ⟨nr, h3, ns, a32, a64, h2, off⟩ := (cycleEndRouting_iff u).1 atEnd
      obtain ⟨_, z, hz, eq⟩ := CycleEndRoute.ssAdvance_off_at u nr h3 ns a32 a64 h2 off
      cases hz.symm.trans he
      exact eq
    · cases he
      rfl
  have e : savedView t = savedView s := by
    unfold savedView at hkeep ⊢
    rw [htu]
    exact hkeep
  simp only [savedView, Prod.mk.injEq] at e
  obtain ⟨sp, gp, vz, fc, fs, bank⟩ := e
  simp [projRegs, elrAt, spsrAt, ht, hel, sp, gp, vz, fc, fs, bank]

end
end IsaWitness.Std.Release
