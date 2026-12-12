/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Frame.Internal.BookScope
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.UserView.CycleExecuteFrames
namespace IsaWitness.Std.Release.Embedding
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000

private theorem book_guard (s : State) (gp : Bool) :
    W bookkeepingReg (Register.InGuardedPage.set gp s.regs) s = W Register.InGuardedPage gp s := by
  simp [W, bookkeepingReg, Register.InGuardedPage, Regs.ref_Bool, LocAlg.regmap_set_self]
  all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)

#prop_gen ArmFull.Functions.AlignmentEnforced BookKeep GuardAuto by write_keep_tac BookKeep GuardAuto
#prop_gen ArmFull.Functions.BigEndian BookKeep GuardAuto by write_keep_tac BookKeep GuardAuto

/-- Changing only the guarded-page bit is a bookkeeping write. The debug and translation queries ignore it. -/
theorem guardEffects (s : State) (gp : Bool) (h : Debug.Off s) (hm : Mem.Store.MemPremises s) :
    let t := { s with regs := Register.InGuardedPage.set gp s.regs }
    Debug.Off t ∧ Mem.Store.MemPremises t ∧ (∀ va, cfgAt t va = cfgAt s va) ∧
      ∀ k, runVal (BigEndian k) t = runVal (BigEndian k) s := by
  let r := Register.InGuardedPage.set gp s.regs
  obtain ⟨word, edscr, hde, tda, status⟩ := h.noHalt.edscr
  have hd : Debug.Off (W bookkeepingReg r s) :=
    ⟨h.mdscr, ⟨⟨word, CycleAddress.answers_write
      ((BookKeep.iff _).1 (BookAuto.ArmFull.Functions.EDSCR_read _)) s r edscr, hde, tda, status⟩,
      CycleAddress.answers_write ((BookKeep.iff _).1 (BookAuto.ArmFull.Functions.EDECCR_read _)) s r h.noHalt.edeccr,
      h.noHalt.edecr⟩,
      CycleAddress.answers_write ((BookKeep.iff _).1 (BookAuto.ArmFull.Functions.StatisticalProfilingEnabled _)) s r h.speOff,
      h.speIdle,
      CycleAddress.answers_write ((BookKeep.iff _).1 (BookAuto.ArmFull.Functions.BranchRecordAllowed _)) s r h.brbeOff⟩
  have hm' : Mem.Store.MemPremises (W bookkeepingReg r s) :=
    ⟨hm.lse2, hm.noMTE2, by
      simpa only [FetchCongr.runVal_write
        ((BookKeep.iff _).1 (GuardAuto.ArmFull.Functions.AlignmentEnforced _))] using hm.noAlignCheck⟩
  have he : ∀ k, runVal (BigEndian k) (W bookkeepingReg r s) = runVal (BigEndian k) s :=
    fun k => FetchCongr.runVal_write ((BookKeep.iff _).1 (GuardAuto.ArmFull.Functions.BigEndian k)) r s
  have hc := BookScope.cfgAt_Book s r
  have eq : W bookkeepingReg r s = W Register.InGuardedPage gp s := book_guard s gp
  rw [eq] at hd hm' he hc
  exact ⟨hd, hm', hc, he⟩
end IsaWitness.Std.Release.Embedding
end
