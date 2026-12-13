/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.AbsTactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Simultaneous `BTypeCompatible` + `__InstructionStep` write-keep predicate (`FetchKeep`)

Proves `WKeep Register.BTypeCompatible p ∧ WKeep Register.__InstructionStep p` in a single
`#prop_gen` pass using `WKeep.AbsTactic`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std (State)
open IsaWitness.Std.Translate

set_option Elab.async false

namespace IsaWitness.Std.UserView.FetchCongrProof

/-- Register files related by a single write to `BTypeCompatible` or `__InstructionStep`. -/
def fetchSameRegs (a b : Regs) : Prop :=
  sameRegs Register.BTypeCompatible a b ∨ sameRegs Register.__InstructionStep a b

/-- `p` commutes with writes to both `BTypeCompatible` and `__InstructionStep`. -/
@[irreducible] def FetchKeep {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) : Prop :=
  WKeep Register.BTypeCompatible p ∧ WKeep Register.__InstructionStep p

theorem FetchKeep.iff {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) :
    FetchKeep p ↔ WKeep Register.BTypeCompatible p ∧ WKeep Register.__InstructionStep p := by
  unfold FetchKeep; exact Iff.rfl

theorem FetchKeep.closed : ClosedRL fetchSameRegs @FetchKeep where
  pure a := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).pure a, (wClosed Register.__InstructionStep).pure a⟩
  bind p f hp hf := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).bind p f ((FetchKeep.iff _).1 hp).1
       (fun x => ((FetchKeep.iff _).1 (hf x)).1),
     (wClosed Register.__InstructionStep).bind p f ((FetchKeep.iff _).1 hp).2
       (fun x => ((FetchKeep.iff _).1 (hf x)).2)⟩
  throw e := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).throw e, (wClosed Register.__InstructionStep).throw e⟩
  readReg r hr := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).readReg r (fun a b h => hr a b (.inl h)),
     (wClosed Register.__InstructionStep).readReg r (fun a b h => hr a b (.inr h))⟩
  logEvent e := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).logEvent e, (wClosed Register.__InstructionStep).logEvent e⟩
  occLabel n := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).occLabel n, (wClosed Register.__InstructionStep).occLabel n⟩
  chooseAt q l := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).chooseAt q l,
     (wClosed Register.__InstructionStep).chooseAt q l⟩
  choose q := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).choose q, (wClosed Register.__InstructionStep).choose q⟩
  writeByte a v := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).writeByte a v,
     (wClosed Register.__InstructionStep).writeByte a v⟩
  tryCatch p h hp hh := (FetchKeep.iff _).2
    ⟨(wClosed Register.BTypeCompatible).tryCatch p h ((FetchKeep.iff _).1 hp).1
       (fun e => ((FetchKeep.iff _).1 (hh e)).1),
     (wClosed Register.__InstructionStep).tryCatch p h ((FetchKeep.iff _).1 hp).2
       (fun e => ((FetchKeep.iff _).1 (hh e)).2)⟩

theorem FetchKeep.writeReg {τ : Type} (r : RegisterRef Regs τ) (v : τ)
    (hB : ∀ w s, Register.BTypeCompatible.set w (r.set v s) =
      r.set v (Register.BTypeCompatible.set w s))
    (hS : ∀ w s, Register.__InstructionStep.set w (r.set v s) =
      r.set v (Register.__InstructionStep.set w s)) :
    FetchKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeReg r v) :=
  (FetchKeep.iff _).2 ⟨writeRegW _ _ _ hB, writeRegW _ _ _ hS⟩

theorem runVal_write {α τ : Type} {r : RegisterRef Regs τ} {f : SailM α} (h : WKeep r f)
    (v : τ) (s : State) : runVal f (W r v s) = runVal f s := by
  have eqRun := run_eq r h v s
  change f (W r v s) = _ at eqRun
  unfold runVal
  rw [eqRun]
  cases f s <;> rfl

set_option hygiene false in
macro "fk_reg" : tactic =>
  `(tactic| (intro a b h; rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> rfl))

set_option hygiene false in
macro "fetch_keep_tac " pfx:ident : tactic =>
  `(tactic| repeat (first
    | ev_abs_let_beta
    | rl_heads FetchKeep.closed resolving fk_reg
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        refine FetchKeep.writeReg _ _ ?_ ?_ <;> wk_reg)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg;
        refine FetchKeep.writeReg _ _ ?_ ?_ <;> wk_reg)
    | ev_known_inst $pfx
    | rl_prims FetchKeep.closed resolving fk_reg
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

end IsaWitness.Std.UserView.FetchCongrProof
