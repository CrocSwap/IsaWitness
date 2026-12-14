/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

namespace IsaWitness.Std.UserView.CycleAddress

def advSameRegs (a b : Regs) : Prop :=
  sameRegs Register.ShouldAdvanceIT a b ∨ sameRegs Register.ShouldAdvanceSS a b

@[irreducible] def AdvKeep {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) : Prop :=
  WKeep Register.ShouldAdvanceIT p ∧ WKeep Register.ShouldAdvanceSS p

theorem AdvKeep.iff {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) :
    AdvKeep p ↔ WKeep Register.ShouldAdvanceIT p ∧ WKeep Register.ShouldAdvanceSS p := by
  unfold AdvKeep; exact Iff.rfl

theorem AdvKeep.it {α : Type} {p : IsaWitness.Std.Kit.Closure.M α} (h : AdvKeep p) :
    WKeep Register.ShouldAdvanceIT p := ((AdvKeep.iff _).1 h).1

theorem AdvKeep.ss {α : Type} {p : IsaWitness.Std.Kit.Closure.M α} (h : AdvKeep p) :
    WKeep Register.ShouldAdvanceSS p := ((AdvKeep.iff _).1 h).2

theorem AdvKeep.closed : ClosedRL advSameRegs @AdvKeep where
  pure a := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).pure a, (wClosed Register.ShouldAdvanceSS).pure a⟩
  bind p f hp hf := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).bind p f ((AdvKeep.iff _).1 hp).1
       (fun x => ((AdvKeep.iff _).1 (hf x)).1),
     (wClosed Register.ShouldAdvanceSS).bind p f ((AdvKeep.iff _).1 hp).2
       (fun x => ((AdvKeep.iff _).1 (hf x)).2)⟩
  throw e := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).throw e, (wClosed Register.ShouldAdvanceSS).throw e⟩
  readReg r hr := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).readReg r (fun a b h => hr a b (.inl h)),
     (wClosed Register.ShouldAdvanceSS).readReg r (fun a b h => hr a b (.inr h))⟩
  logEvent e := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).logEvent e, (wClosed Register.ShouldAdvanceSS).logEvent e⟩
  occLabel n := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).occLabel n, (wClosed Register.ShouldAdvanceSS).occLabel n⟩
  chooseAt q l := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).chooseAt q l,
     (wClosed Register.ShouldAdvanceSS).chooseAt q l⟩
  choose q := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).choose q, (wClosed Register.ShouldAdvanceSS).choose q⟩
  writeByte a v := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).writeByte a v,
     (wClosed Register.ShouldAdvanceSS).writeByte a v⟩
  tryCatch p h hp hh := (AdvKeep.iff _).2
    ⟨(wClosed Register.ShouldAdvanceIT).tryCatch p h ((AdvKeep.iff _).1 hp).1
       (fun e => ((AdvKeep.iff _).1 (hh e)).1),
     (wClosed Register.ShouldAdvanceSS).tryCatch p h ((AdvKeep.iff _).1 hp).2
       (fun e => ((AdvKeep.iff _).1 (hh e)).2)⟩

theorem AdvKeep.writeReg {τ : Type} (r : RegisterRef Regs τ) (v : τ)
    (hI : ∀ w s, Register.ShouldAdvanceIT.set w (r.set v s) =
      r.set v (Register.ShouldAdvanceIT.set w s))
    (hS : ∀ w s, Register.ShouldAdvanceSS.set w (r.set v s) =
      r.set v (Register.ShouldAdvanceSS.set w s)) :
    AdvKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeReg r v) :=
  (AdvKeep.iff _).2 ⟨writeRegW _ _ _ hI, writeRegW _ _ _ hS⟩

theorem runVal_write {α τ : Type} {r : RegisterRef Regs τ} {f : SailM α} (h : WKeep r f)
    (v : τ) (s : State) : runVal f (W r v s) = runVal f s := by
  have eqRun := run_eq r h v s
  change f (W r v s) = _ at eqRun
  unfold runVal
  rw [eqRun]
  cases f s <;> rfl

set_option hygiene false in
macro "ak_reg" : tactic =>
  `(tactic| (intro a b h; rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> rfl))

set_option hygiene false in
macro "adv_keep_tac " pfx:ident : tactic =>
  `(tactic| repeat (first
    | ev_beta
    | rl_heads AdvKeep.closed resolving ak_reg
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        refine AdvKeep.writeReg _ _ ?_ ?_ <;> wk_reg)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg;
        refine AdvKeep.writeReg _ _ ?_ ?_ <;> wk_reg)
    | ev_known_i $pfx
    | rl_prims AdvKeep.closed resolving ak_reg
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

end IsaWitness.Std.UserView.CycleAddress
