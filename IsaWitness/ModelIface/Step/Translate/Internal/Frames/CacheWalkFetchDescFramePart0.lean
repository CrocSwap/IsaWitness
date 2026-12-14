/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.RL.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Step.Shims
meta import Lean

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView.Decode.CacheWalk

@[irreducible] def WalkKeep {α : Type} (p : SailM α) : Prop := Preserves walkSnapshot p

theorem walkKeep_iff {α : Type} (p : SailM α) :
    WalkKeep p ↔ Preserves walkSnapshot p := by
  unfold WalkKeep; exact Iff.rfl

theorem walkKeep_closed : ClosedRL Eq @WalkKeep := by
  refine {
    pure := fun _ => (walkKeep_iff _).2 fun _ => rfl
    bind := fun p f hp hf => (walkKeep_iff _).2 fun s => by
      have h1 := (walkKeep_iff _).1 hp s
      simp only [bind, EStateM.bind, stateOf] at h1 ⊢
      cases hps : p s with
      | error e u => rw [hps] at h1; exact h1
      | ok v u => rw [hps] at h1; exact ((walkKeep_iff _).1 (hf v) u).trans h1
    throw := fun _ => (walkKeep_iff _).2 fun _ => rfl
    readReg := fun _ _ => (walkKeep_iff _).2 fun _ => rfl
    logEvent := fun _ => (walkKeep_iff _).2 fun _ => rfl
    occLabel := fun _ => (walkKeep_iff _).2 fun _ => rfl
    chooseAt := fun _ _ => (walkKeep_iff _).2 fun _ => rfl
    choose := fun _ => (walkKeep_iff _).2 fun _ => rfl
    writeByte := fun _ _ => (walkKeep_iff _).2 fun _ => rfl
    tryCatch := fun p f hp hf => (walkKeep_iff _).2 fun s => by
      have h1 := (walkKeep_iff _).1 hp s
      simp only [EStateM.tryCatch, stateOf] at h1 ⊢
      cases hps : p s with
      | ok v u => rw [hps] at h1; exact h1
      | error e u => rw [hps] at h1; exact ((walkKeep_iff _).1 (hf e) u).trans h1
  }

theorem walkKeep_writeReg {α : Type} (r : RegisterRef Regs α) (v : α)
    (h : ∀ regs, Footprint.restore walkWrites default (r.set v regs) =
      Footprint.restore walkWrites default regs) :
    WalkKeep (PreSail.writeReg r v) :=
  (walkKeep_iff _).2 fun s => by
    simp only [PreSail.writeReg_apply, stateOf, walkSnapshot, h]

theorem walkKeep_w_gic_pending (v : Option InterruptID) :
    WalkKeep (PreSail.writeReg Register.__GIC_Pending v) :=
  walkKeep_writeReg _ _ fun regs => by
    simp only [walkWrites, Footprint.restore, Loc.copy, Register.__GIC_Pending,
      Regs.ref_Option_InterruptID, List.foldl]
    congr 1; funext k; by_cases h1 : k = .__GIC_Pending <;> simp [RegMap.set, h1]
theorem walkKeep_w_gic_active (v : Option InterruptID) :
    WalkKeep (PreSail.writeReg Register.__GIC_Active v) :=
  walkKeep_writeReg _ _ fun regs => by
    simp only [walkWrites, Footprint.restore, Loc.copy, Register.__GIC_Active,
      Regs.ref_Option_InterruptID, List.foldl]
    congr 1; funext k
    by_cases h1 : k = .__GIC_Pending <;> by_cases h2 : k = .__GIC_Active <;>
      simp [RegMap.set, h1, h2]
theorem walkKeep_w_num_bp (v : Int) :
    WalkKeep (PreSail.writeReg Register.NUM_BREAKPOINTS v) :=
  walkKeep_writeReg _ _ fun regs => by
    simp only [walkWrites, Footprint.restore, Loc.copy, Register.NUM_BREAKPOINTS,
      Regs.ref_Int, List.foldl]
    congr 1; funext k
    by_cases h1 : k = .__num_ctx_breakpoints <;> by_cases h2 : k = .NUM_WATCHPOINTS <;>
      by_cases h3 : k = .NUM_BREAKPOINTS <;> simp [RegMap.set, h1, h2, h3]
theorem walkKeep_w_num_wp (v : Int) :
    WalkKeep (PreSail.writeReg Register.NUM_WATCHPOINTS v) :=
  walkKeep_writeReg _ _ fun regs => by
    simp only [walkWrites, Footprint.restore, Loc.copy, Register.NUM_WATCHPOINTS,
      Regs.ref_Int, List.foldl]
    congr 1; funext k
    by_cases h1 : k = .__num_ctx_breakpoints <;> by_cases h2 : k = .NUM_WATCHPOINTS <;>
      simp [RegMap.set, h1, h2]
theorem walkKeep_w_num_ctx_bp (v : Int) :
    WalkKeep (PreSail.writeReg Register.__num_ctx_breakpoints v) :=
  walkKeep_writeReg _ _ fun regs => by
    simp only [walkWrites, Footprint.restore, Loc.copy, Register.__num_ctx_breakpoints,
      Regs.ref_Int, List.foldl]
    congr 1; funext k; by_cases h1 : k = .__num_ctx_breakpoints <;> simp [RegMap.set, h1]
theorem walkKeep_w_gicc_ctlr (v : BitVec 32) :
    WalkKeep (PreSail.writeReg Register.GICC_CTLR v) :=
  walkKeep_writeReg _ _ fun regs => by
    simp only [walkWrites, Footprint.restore, Loc.copy, Register.GICC_CTLR,
      Regs.ref_BitVec_32, List.foldl]
    congr 1; funext k; by_cases h1 : k = .GICC_CTLR <;> simp [RegMap.set, h1]
theorem walkKeep_w_igp (v : Bool) :
    WalkKeep (PreSail.writeReg Register.InGuardedPage v) :=
  walkKeep_writeReg _ _ fun regs => by
    simp only [walkWrites, Footprint.restore, Loc.copy, Register.InGuardedPage,
      Regs.ref_Bool, List.foldl]
    congr 1; funext k; by_cases h1 : k = .InGuardedPage <;> simp [RegMap.set, h1]

theorem walkKeep_range (l : ChoiceLabel) (lo hi : Int) :
    WalkKeep (PreSail.undefined_range_at l lo hi) := by
  unfold PreSail.undefined_range_at
  split
  · exact walkKeep_closed.bind _ _ (walkKeep_closed.chooseAt _ _) fun _ => walkKeep_closed.pure _
  · exact walkKeep_closed.throw _

theorem walkKeep_pick {α : Type} (l : ChoiceLabel) (xs : List α) :
    WalkKeep (PreSail.internal_pick_at l xs) := by
  cases xs with
  | nil => exact walkKeep_closed.throw _
  | cons _ _ =>
    unfold PreSail.internal_pick_at
    exact walkKeep_closed.bind _ _ (walkKeep_closed.chooseAt _ _) fun _ => walkKeep_closed.pure _

theorem walkKeep_readByte (addr : Nat) :
    WalkKeep (PreSail.readByte addr : SailM _) :=
  (walkKeep_iff _).2 fun s => by
    unfold PreSail.readByte
    simp only [bind, EStateM.bind, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, stateOf, walkSnapshot]
    cases s.mem.get? addr <;> rfl

theorem walkKeep_readBytes (n : Nat) :
    ∀ addr : Nat, WalkKeep (PreSail.readBytes n addr : SailM _) := by
  induction n with
  | zero => intro addr; unfold PreSail.readBytes; exact walkKeep_closed.pure _
  | succ k ih =>
    intro addr
    cases k with
    | zero =>
      unfold PreSail.readBytes
      exact walkKeep_closed.bind _ _ (walkKeep_readByte _) fun _ => walkKeep_closed.pure _
    | succ m =>
      unfold PreSail.readBytes
      exact walkKeep_closed.bind _ _ (walkKeep_readByte _) fun _ =>
        walkKeep_closed.bind _ _ (ih (addr + 1)) fun _ => walkKeep_closed.pure _

theorem walkKeep_memRead {n addrSize vaSize : Nat} {pa : Type}
    (req : Sail.ConcurrencyInterfaceV1.Mem_read_request n addrSize (BitVec vaSize)
      pa Arch.arch_ak) :
    WalkKeep (PreSail.sail_mem_read req) := by
  unfold PreSail.sail_mem_read
  exact walkKeep_closed.bind _ _ (walkKeep_closed.logEvent _) fun _ =>
    walkKeep_closed.bind _ _ (walkKeep_readBytes _ _) fun _ => walkKeep_closed.pure _

open Lean Elab Tactic Meta in
elab "wk_abs_let_beta" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← goalProgram t
  let goalOf (e : Expr) : Expr :=
    let p0_ := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push e) else e
    mkAppN t.getAppFn (t.getAppArgs.pop.push p0_)
  match p with
  | .letE nm ty v b _ =>
    let isProg ← forallTelescope ty fun _ r => do
      let pt ← inferType p
      isDefEq r pt
    if isProg then throwError "is program let"
    let g1ty ← withLocalDeclD nm ty fun x => mkForallFVars #[x] (goalOf (b.instantiate1 x))
    let g1 ← mkFreshExprSyntheticOpaqueMVar g1ty
    g.assign (mkApp g1 v)
    let (_, g1_) ← g1.mvarId!.intro1
    replaceMainGoal [g1_]
  | .app (.lam nm ty b _) v =>
    let isProg ← forallTelescope ty fun _ r => do
      let pt ← inferType p
      isDefEq r pt
    if isProg then throwError "is program beta"
    let g1ty ← withLocalDeclD nm ty fun x => mkForallFVars #[x] (goalOf (b.instantiate1 x))
    let g1 ← mkFreshExprSyntheticOpaqueMVar g1ty
    g.assign (mkApp g1 v)
    let (_, g1_) ← g1.mvarId!.intro1
    replaceMainGoal [g1_]
  | _ => throwError "not value let or beta"

#prop_gen_slice ArmFull.Functions.FetchDescriptor WalkKeep WalkKeepAuto 0 100 by
  repeat' (first
    | wk_abs_let_beta
    | rl_heads walkKeep_closed resolving (intro _ _ h; exact congrArg _ h)
    | exact walkKeep_w_gic_pending _
    | exact walkKeep_w_gic_active _
    | exact walkKeep_w_num_bp _
    | exact walkKeep_w_num_wp _
    | exact walkKeep_w_num_ctx_bp _
    | exact walkKeep_w_gicc_ctlr _
    | exact walkKeep_w_igp _
    | exact walkKeep_range _ _ _
    | exact walkKeep_pick _ _
    | exact walkKeep_memRead _
    | ev_known_i WalkKeepAuto
    | rl_prims walkKeep_closed resolving (intro _ _ h; exact congrArg _ h)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))


end IsaWitness.Std.UserView.Decode.CacheWalk
end
