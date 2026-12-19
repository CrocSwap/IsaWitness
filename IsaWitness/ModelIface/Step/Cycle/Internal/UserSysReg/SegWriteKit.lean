/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWriteKitDefs
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03B
import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.SegWriteKit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysRegW

namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem execW_of_w03RegDelta {W : Footprint} {sX s u : State}
    (hs : ExecInvW W sX s) (hd : W03RegDelta s.regs u.regs)
    (hm : u.mem = s.mem) (ht : u.tags = s.tags) :
    ExecW sX u := by
  exact IsaWitness.ModelIface.Step.SysReg.execW_of_w03RegDelta hs hd hm ht

theorem gt_of_writeOutcome {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) {m : SailM Unit}
    (hm : ∀ s, ExecInvW W sX s → SysRegWriteOutcome s (m s)) :
    GT W sX E m := by
  intro s hs
  rcases hm s hs with ⟨u, hrun, hr, hm', ht⟩ | ⟨u, target, ec, htarget, hec, hrun, hr, hm', ht⟩ |
      ⟨u, hrun, hd, hm', ht⟩
  · rw [hrun]
    refine ⟨by decide, ?_⟩
    simp only [IsExceptionTaken]
    exact weakOfInv (sI_same s u hr hm' ht hs)
  · rw [hrun]
    have hu : ExecInvW W sX u := sI_same s u hr hm' ht hs
    have hec' : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29 := by
      rcases hec with rfl | rfl | rfl | rfl <;> decide
    rcases htarget with rfl | ⟨rfl, he2⟩ | rfl
    · exact g_trap1 ctx ec hec' u hu
    · have he2X : SimdAccess.el2At sX.regs = true := by
        rw [← el2At_of_execInvW hs]; exact he2
      exact g_trap2 ctx he2X ec hec' u hu
    · exact g_trap3 ctx ec hec' u hu
  · rw [hrun]
    exact execW_of_w03RegDelta hs hd hm' ht

end IsaWitness.ModelIface.Step.SysReg.Projected
