/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SysAccessProjection
public import IsaWitness.Std.Cycle.Proof.TakenRegsFP
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! # D388/A40 SysTrapPC: the EL0 system access trap in `TakenRegs` form, with its return PC

The system access trap call (classes 0, 7 and 24; target EL1, or EL2 when enabled) reached from EL0, stated on the
handler alone (independent of dispatch):
* `sysTrapPC_takenRegs`: `RunOK2 Is (projRegs = projRegs sX) (TakenRegs sX)`, the leaf shape `ErrorCalls` consumes;
* `sysTrapPC_takenRegsFP`: the same with `TakenRegsFP` (via `takenRegsFP_of_takenRegs`);
* `sysTrapPC_elr`: the taken state is at the target level, its `ELR` is the faulting PC, and it is
  epilogue-ready with the projection of the call state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **SysTrapPC, `TakenRegs` form.** -/
theorem sysTrapPC_takenRegs {Is : State → Prop} {sX s : State} {el : BitVec 2} {ec : Int}
    (hE : ExecW sX s) (hp : projRegs s = projRegs sX)
    (hT : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true)) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    RunOK2 Is (fun u => projRegs u = projRegs sX) (TakenRegs sX) (AArch64_SystemAccessTrap el ec s) :=
  runOK2_mono_exc (fun _ h => h) (sysAccess_runOK2 hE hp hT hEc)

/-- The same for the schema call. -/
theorem sysTrapPC_call_takenRegs {Is : State → Prop} {sX s : State} {el : BitVec 2} {ec : Int}
    (hE : ExecW sX s) (hp : projRegs s = projRegs sX)
    (hT : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true)) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    RunOK2 Is (fun u => projRegs u = projRegs sX) (TakenRegs sX)
      ((Call.exc (.systemAccessTrap el ec) : Call Unit).run s) :=
  sysTrapPC_takenRegs hE hp hT hEc

/-- **SysTrapPC, `TakenRegsFP` form.** -/
theorem sysTrapPC_takenRegsFP {Is : State → Prop} {sX s : State} {el : BitVec 2} {ec : Int}
    (hE : ExecW sX s) (hp : projRegs s = projRegs sX)
    (hT : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true)) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    RunOK2 Is (fun u => projRegs u = projRegs sX) (TakenRegsFP sX) (AArch64_SystemAccessTrap el ec s) :=
  runOK2_mono_exc (fun _ h => takenRegsFP_of_takenRegs h) (sysTrapPC_takenRegs hE hp hT hEc)

/-- **SysTrapPC, return PC.** -/
theorem sysTrapPC_elr {sX s : State} {el : BitVec 2} {ec : Int}
    (hE : ExecW sX s)
    (hT : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true)) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ t, AArch64_SystemAccessTrap el ec s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s := by
  have hEnc : s.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [thisInstrA64_iff.1 (execW_iff.1 hE).2.1.2]; intro h; cases h
  obtain ⟨t, -, -, hrun, -⟩ := systemAccessTrap_call_taken el ec s hE.1 hE.2.1.1 hEnc hT hEc
  have lvl : el = EL1 ∨ el = EL2 ∨ el = EL3 := by
    rcases hT with rfl | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have avail : haveEL s.regs el = true := by
    rcases hT with rfl | ⟨rfl, hOn⟩
    · rfl
    · exact el2Enabled_haveEL s hOn
  have on2 : el = EL2 → (el2Enabled s).1 = true := by
    rcases hT with rfl | ⟨rfl, hOn⟩
    · intro h; cases h
    · intro _; exact hOn
  obtain ⟨hel, helr, -, proj, ready, -⟩ := systemTrap_projection hE lvl avail on2 (Or.inr hEc) hrun
  exact ⟨t, hrun, hel, helr, ready, proj⟩

end
end IsaWitness.Std.Cycle.Proof
