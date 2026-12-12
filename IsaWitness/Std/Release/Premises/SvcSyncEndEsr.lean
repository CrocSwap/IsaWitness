/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Std.Kit.UserView
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! # D381/A40 (SvcCycleSyndrome b): the cycle epilogue keeps the syndrome registers

The cycle epilogue (`SyncEnd`) from an epilogue-ready state keeps every banked 64-bit system register, so in
particular `ESR_EL1` and `ESR_EL2` (`syncEnd_keeps_esr`). It also keeps the exception level, so it keeps
`Boundary.entryEsr` (`syncEnd_keeps_entryEsr`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

private def bankView (s : State) := s.regs.bank_BitVec_64

source_projection_frame bankView_core : (userEndCore : SailM Unit) using bankView

/-- **The epilogue keeps the banked registers and the exception level.** -/
theorem syncEnd_keeps_bank {s t : State} (h : SyncEnd s t) (ready : CycleEpilogueReady s) :
    t.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 ∧ t.regs.PSTATE.EL = s.regs.PSTATE.EL := by
  have ht := h.2.1.elPreserved
  have he := h.1
  obtain ⟨idle, step⟩ := (cycleEpilogueReady_iff s).1 ready
  obtain ⟨v, u, core, frame⟩ := userEndCore_run s
  cases v
  have hkeep := bankView_core s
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
  refine ⟨?_, ht⟩
  unfold bankView at hkeep
  rw [htu]
  exact hkeep

theorem syncEnd_keeps_esr {s t : State} (h : SyncEnd s t) (ready : CycleEpilogueReady s) :
    t.regs.bank_BitVec_64 .ESR_EL1 = s.regs.bank_BitVec_64 .ESR_EL1 ∧
      t.regs.bank_BitVec_64 .ESR_EL2 = s.regs.bank_BitVec_64 .ESR_EL2 := by
  have hb := (syncEnd_keeps_bank h ready).1
  exact ⟨congrFun hb _, congrFun hb _⟩

theorem syncEnd_keeps_entryEsr {s t : State} (h : SyncEnd s t) (ready : CycleEpilogueReady s) :
    Boundary.entryEsr t = Boundary.entryEsr s := by
  obtain ⟨hb, hel⟩ := syncEnd_keeps_bank h ready
  unfold Boundary.entryEsr
  rw [hb, hel]

end
end IsaWitness.Std.Release
