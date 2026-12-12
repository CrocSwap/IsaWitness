/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SystemTrapProjection
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! # D381/A40 SysAccessProjection: the EL0 system access trap call at the start projection

`systemTrap_projection` (l4-fidelity) specialized to the system access trap call reached from EL0 (classes 0, 7 and
24, target EL1, or EL2 when enabled). The call never ends normally, and it always takes the exception. So for any
invariant `Is` (pipeline: `ExecInvP W sX`) at a call state `s` with `ExecW sX s` and `projRegs s = projRegs sX`, the
result satisfies `RunOK2 Is (fun u => projRegs u = projRegs sX) (fun u => u.regs.PSTATE.EL ≠ 0#2 →
CycleEpilogueReady u ∧ projRegs u = projRegs sX)` (`sysAccess_runOK2`, `sysAccess_call_runOK2`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The end condition of the projected-error run (pipeline `RaiseProjection`). -/
abbrev ProjEnd (sX u : State) : Prop := u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs sX

/-- **SysAccessProjection.** -/
theorem sysAccess_runOK2 {Is : State → Prop} {sX s : State} {el : BitVec 2} {ec : Int}
    (hE : ExecW sX s) (hp : projRegs s = projRegs sX)
    (hT : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true)) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    RunOK2 Is (fun u => projRegs u = projRegs sX) (ProjEnd sX) (AArch64_SystemAccessTrap el ec s) := by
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
  have sup : ec = 20 ∨ ec = 0 ∨ ec = 7 ∨ ec = 24 := Or.inr hEc
  obtain ⟨-, -, -, proj, ready, -⟩ := systemTrap_projection hE lvl avail on2 sup hrun
  rw [hrun]
  refine (runOK2_user _ t).2 ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact fun _ => ⟨ready, proj.trans hp⟩

/-- The same for the schema call `Call.exc (.systemAccessTrap el ec)`. -/
theorem sysAccess_call_runOK2 {Is : State → Prop} {sX s : State} {el : BitVec 2} {ec : Int}
    (hE : ExecW sX s) (hp : projRegs s = projRegs sX)
    (hT : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true)) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    RunOK2 Is (fun u => projRegs u = projRegs sX) (ProjEnd sX)
      ((Call.exc (.systemAccessTrap el ec) : Call Unit).run s) :=
  sysAccess_runOK2 hE hp hT hEc

end
end IsaWitness.Std.Cycle.Proof
