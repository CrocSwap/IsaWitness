/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Model.Closure.WKeep.Defs
import all IsaWitness.Std.Model.Closure.WKeep.Defs
public import IsaWitness.Std.Model.Closure.RL
public import IsaWitness.Std.Model.Tools.ReadCongr.Defs

@[expose] public section

/-!
# Programs that commute with one register write

`WKeep R p`: running `p` after writing `v` to register `R` is running `p` and then writing `v`:
`p (W R v s) = mapFin (W R v) (p s)` for every `v` and `s`, where `W R v s := { s with regs := R.set v s.regs }`.
So `p` never reads `R` and never writes anything the write to `R` overlaps. Value, exception and every other
state field agree, draws included: the write leaves `choiceState` / `choiceOcc` alone, so draws see the same
labels and the same oracle state.

`WKeep R` is `ClosedRL (sameRegs R)` (`wClosed`): a register read needs `r.get` to agree across the write, a
register write `r := x` needs `R.set v` and `r.set x` to commute. Both side conditions are closed per register by
`reg_read_eq` (definitional unfolding / bank-map laws). The generator therefore proves `WKeep R` for whole call
graphs from the code, callees first and memoised, with no decision-tree drive.

Usage (one constant per written register, since `#prop_gen` keys lemmas by the property's name):

    write_keep IgpKeep : Register.InGuardedPage       -- defines `IgpKeep`, `IgpKeep.closed`, macro-free
    #prop_gen ArmFull.Functions.AArch64_GetS1TTWParams IgpKeep IgpKeepAuto by write_keep_tac IgpKeep IgpKeepAuto

and then `WKeep.okVal_eq _ ((IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams r ss va)) v s :
okVal (AArch64_GetS1TTWParams r ss va (W R v s)) = okVal (AArch64_GetS1TTWParams r ss va s)`
(`okVal (m s)` is `Translate.Equiv.runVal m s` by definition).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure.WKeep
set_option autoImplicit false

open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.RL (ClosedRL)

section
variable {τ : Type} (R : RegisterRef Regs τ)

theorem wKeep_iff {α : Type} (p : M α) : WKeep R p ↔ ∀ v s, p (W R v s) = mapFin (W R v) (p s) := by
  unfold WKeep; exact Iff.rfl

theorem of_eq {α : Type} (p : M α) (h : ∀ v s, p (W R v s) = mapFin (W R v) (p s)) : WKeep R p :=
  (wKeep_iff R p).2 h

theorem pureW {α : Type} (a : α) : WKeep R (pure a : M α) := of_eq R _ (fun _ _ => rfl)

theorem throwW {α : Type} (e : Sail.Error ArmFull.exception) : WKeep R (EStateM.throw e : M α) :=
  of_eq R _ (fun _ _ => rfl)

theorem bindW {α β : Type} (p : M α) (f : α → M β) (hp : WKeep R p) (hf : ∀ a, WKeep R (f a)) :
    WKeep R (p >>= f) := by
  refine of_eq R _ (fun v s => ?_)
  have h0 := (wKeep_iff R p).1 hp v s
  show EStateM.bind p f (W R v s) = mapFin (W R v) (EStateM.bind p f s)
  simp only [EStateM.bind]
  rw [h0]
  cases p s with
  | ok a t => exact (wKeep_iff R _).1 (hf a) v t
  | error e t => rfl

theorem tryCatchW {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α) (hp : WKeep R p)
    (hh : ∀ e, WKeep R (h e)) : WKeep R (EStateM.tryCatch p h : M α) := by
  refine of_eq R _ (fun v s => ?_)
  have h0 := (wKeep_iff R p).1 hp v s
  simp only [EStateM.tryCatch]
  rw [h0]
  cases p s with
  | ok a t => rfl
  | error e t => exact (wKeep_iff R _).1 (hh e) v t

theorem readRegW {α : Type} (r : RegisterRef Regs α) (hr : ∀ a b, sameRegs R a b → r.get a = r.get b) :
    WKeep R (readReg r : M α) := by
  refine of_eq R _ (fun v s => ?_)
  have := hr s.regs (R.set v s.regs) ⟨v, rfl⟩
  show EStateM.Result.ok (r.get (R.set v s.regs)) (W R v s) = EStateM.Result.ok (r.get s.regs) (W R v s)
  rw [← this]

theorem writeRegW {α : Type} (r : RegisterRef Regs α) (x : α)
    (hc : ∀ (v : τ) (a : Regs), R.set v (r.set x a) = r.set x (R.set v a)) :
    WKeep R (writeReg r x : M PUnit) := by
  refine of_eq R _ (fun v s => ?_)
  show EStateM.Result.ok PUnit.unit { W R v s with regs := r.set x (R.set v s.regs) } =
    EStateM.Result.ok PUnit.unit (W R v { s with regs := r.set x s.regs })
  simp only [W, hc]

theorem logEventW (e : Sail.ConcurrencyInterfaceV1.Event) :
    WKeep R (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) := of_eq R _ (fun _ _ => rfl)

theorem occLabelW (n : Nat) : WKeep R (occLabel n : M ChoiceLabel) := of_eq R _ (fun _ _ => rfl)

theorem chooseAtW (q : Sail.Primitive) (l : ChoiceLabel) :
    WKeep R (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect) := of_eq R _ (fun _ _ => rfl)

theorem chooseW (q : Sail.Primitive) :
    WKeep R (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect) := of_eq R _ (fun _ _ => rfl)

theorem writeByteW (a : Nat) (v : BitVec 8) :
    WKeep R (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit) := of_eq R _ (fun _ _ => rfl)

theorem wClosed : ClosedRL (sameRegs R) (WKeep R) where
  pure := pureW R
  bind := bindW R
  throw := throwW R
  readReg := readRegW R
  logEvent := logEventW R
  occLabel := occLabelW R
  chooseAt := chooseAtW R
  choose := chooseW R
  writeByte := writeByteW R
  tryCatch := tryCatchW R

/-- The value (and success) of `p` is unchanged by the write: `okVal` is `Translate.Equiv.runVal`. -/
theorem okVal_eq {α : Type} {p : M α} (h : WKeep R p) (v : τ) (s : St) :
    IsaWitness.Std.Kit.Tools.ReadCongr.okVal (p (W R v s)) = IsaWitness.Std.Kit.Tools.ReadCongr.okVal (p s) := by
  rw [(wKeep_iff R p).1 h v s]
  cases p s <;> rfl

/-- The full result is the original one with the write applied to the final state. -/
theorem run_eq {α : Type} {p : M α} (h : WKeep R p) (v : τ) (s : St) :
    p { s with regs := R.set v s.regs } = mapFin (W R v) (p s) := (wKeep_iff R p).1 h v s

end

/-- `write_keep Name : R` defines `Name := WKeep R` (one constant per written register, for `#prop_gen`) and
`Name.closed : ClosedRL (sameRegs R) @Name`. -/
macro "write_keep " name:ident " : " reg:term : command => do
  let closed := Lean.mkIdent (name.getId ++ `closed)
  let iff := Lean.mkIdent (name.getId ++ `iff)
  `(@[irreducible] def $name {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) : Prop :=
        IsaWitness.Std.Kit.Closure.WKeep.WKeep $reg p
    theorem $iff {α : Type} (p : IsaWitness.Std.Kit.Closure.M α) :
        $name p ↔ IsaWitness.Std.Kit.Closure.WKeep.WKeep $reg p := by unfold $name; exact Iff.rfl
    theorem $closed : IsaWitness.Std.Kit.Closure.RL.ClosedRL (IsaWitness.Std.Kit.Closure.WKeep.sameRegs $reg)
        @$name := by
      have C := IsaWitness.Std.Kit.Closure.WKeep.wClosed $reg
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [$iff:ident] at * <;>
        first
        | exact C.pure _ | exact C.throw _ | exact C.logEvent _ | exact C.occLabel _ | exact C.chooseAt _ _
        | exact C.choose _ | exact C.writeByte _ _
        | (apply C.readReg; assumption)
        | (apply C.bind <;> assumption)
        | (apply C.tryCatch <;> assumption))

/-- Close a `Name` goal (`write_keep Name : R`) over the ArmFull constructs and generated callee lemmas `pfx.f`. -/
macro "write_keep_tac " name:ident pfx:ident : tactic => do
  let closed := Lean.mkIdent (name.getId ++ `closed)
  let iff := Lean.mkIdent (name.getId ++ `iff)
  `(tactic| repeat' (first
    | rl_heads $closed resolving wk_reg
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        rw [$iff:ident]; refine IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg;
        rw [$iff:ident]; refine IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)
    | ev_known $pfx
    | rl_prims $closed resolving wk_reg
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

end IsaWitness.Std.Kit.Closure.WKeep
