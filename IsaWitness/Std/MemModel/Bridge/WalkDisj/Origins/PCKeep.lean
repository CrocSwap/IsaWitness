/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.RegsSame
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SupplyPred

@[expose] public noncomputable section
/-!
# D2771: `PCKeep p`, a normal return of `p` keeps `_PC`

The fetch of a cycle reads `_PC`. The no-GIC-fetch hypothesis of the top theorem is stated at the
start state's `_PC`, so the steps of `__TopLevel` before `__FetchInstr` must keep `_PC` on every
normal return. They may change it on an error exit: `BranchTo` before `EndOfInstruction` in
`FailTransaction__1` and `AArch64_TakeException` (`EndOfInstruction` throws `ExceptionTaken`).
None of those steps runs a `tryCatch`, so the ok-exit property needs no rule for it.

`OEL0P` is `OEL0S` together with `_PC u = _PC s`; `origS_pc` lifts an `OrigS` lemma at `OEL0S` to
`OEL0P` by `PCKeep`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-- A normal return of `p` keeps `_PC`. -/
def PCKeep {α : Type} (p : M α) : Prop :=
  ∀ (u : St) (a : α) (t : St), p u = .ok a t → Register._PC.get t.regs = Register._PC.get u.regs

theorem pk_of_rs {α : Type} {p : M α} (hp : RegsSame p) : PCKeep p :=
  fun _ _ _ h => by rw [rs_ok hp h]

theorem pk_pure {α : Type} (a : α) : PCKeep (pure a : M α) := pk_of_rs (rs_pure a)
theorem pk_throw {α : Type} (e : Sail.Error ArmFull.exception) : PCKeep (EStateM.throw e : M α) :=
  pk_of_rs (rs_throw e)
theorem pk_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) : PCKeep (readReg r : M α) :=
  pk_of_rs (rs_readReg r)
theorem pk_occ (n : Nat) : PCKeep (occLabel n : M ChoiceLabel) := pk_of_rs (rs_occ n)
theorem pk_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    PCKeep (PreSail.chooseAt q l : M q.reflect) := pk_of_rs (rs_chooseAt q l)
theorem pk_choose (q : Sail.Primitive) : PCKeep (PreSail.choose q : M q.reflect) :=
  pk_of_rs (rs_choose q)
theorem pk_log (e : Sail.ConcurrencyInterfaceV1.Event) : PCKeep (PreSail.logEvent e : M Unit) :=
  pk_of_rs (rs_log e)

theorem pk_bind {α β : Type} (p : M α) (f : α → M β) (hp : PCKeep p) (hf : ∀ a, PCKeep (f a)) :
    PCKeep (p >>= f) := by
  intro u b t h
  cases hpu : p u with
  | error e t' => rw [bind_err hpu] at h; cases h
  | ok a t' => rw [bind_ok hpu] at h; exact (hf a t' b t h).trans (hp u a t' hpu)

/-- A write to a register other than `_PC`: the generator gives `hpc` as `fun _ => rfl`, which
the kernel accepts exactly when `r` is not `_PC`. -/
theorem pk_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (hpc : ∀ regs : ArmFull.Regs, Register._PC.get (r.set v regs) = Register._PC.get regs) :
    PCKeep (writeReg r v : M PUnit) := by
  intro u a t ht
  simp only [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, EStateM.Result.ok.injEq] at ht
  rcases ht with ⟨_, rfl⟩
  exact hpc u.regs


/-! ## Steps followed by an unconditional throw

`BranchTo` writes `_PC`; in the prefix it is always followed by `EndOfInstruction`, which throws
`ExceptionTaken`, so the bind never returns normally and keeps `_PC` vacuously. -/

/-- `p` never returns normally. -/
def NoRet {α : Type} (p : M α) : Prop := ∀ (u : St) (a : α) (t : St), p u ≠ .ok a t

theorem pk_of_noret {α : Type} {p : M α} (h : NoRet p) : PCKeep p :=
  fun u a t ht => (h u a t ht).elim

theorem noret_bind {α β : Type} (p : M α) (f : α → M β) (hf : ∀ a, NoRet (f a)) :
    NoRet (p >>= f) := by
  intro u b t h
  cases hpu : p u with
  | error e t' => rw [bind_err hpu] at h; cases h
  | ok a t' => rw [bind_ok hpu] at h; exact hf a t' b t h

theorem noret_throw {α : Type} (e : Sail.Error ArmFull.exception) :
    NoRet (EStateM.throw e : M α) := fun _ _ _ h => by cases h

theorem noret_endOfInstruction : NoRet (EndOfInstruction () : M Unit) := fun _ _ _ h => by
  cases h

theorem noret_ite {α : Type} (c : Prop) [h : Decidable c] (a b : M α) (ha : NoRet a)
    (hb : NoRet b) : NoRet (ite c a b) := by
  cases h with
  | isFalse _ => exact hb
  | isTrue _ => exact ha

theorem pcKeepClosed : ClosedCore @PCKeep where
  pure := pk_pure
  throw := pk_throw
  bind := pk_bind
  chooseAt := pk_chooseAt

/-! ## `OEL0P`: `OEL0S` with the start state's `_PC` -/

/-- `OEL0S` and the live `_PC` is the start state's. -/
def OEL0P : OPred := fun s m u =>
  OEL0S s m u ∧ Register._PC.get u.regs = Register._PC.get s.regs

theorem oel0P_imp_S : OImp OEL0P OEL0S := fun _ _ _ h => h.1

/-- An `OrigS` lemma at `OEL0S` and `PCKeep` give the lemma at `OEL0P`. The SEE-exit target `E`
is unchanged. -/
theorem origS_pc {E : OPred} {α : Type} {p : M α} (h : OrigS E OEL0S OEL0S p) (hk : PCKeep p) :
    OrigS E OEL0P OEL0P p := by
  refine ⟨⟨h.1.1, fun s m u hu hside => ?_⟩, fun s m u hu hside => h.2 s m u hu.1 hside⟩
  obtain ⟨h1, h2, h3⟩ := h.1.2 s m u hu.1 hside
  exact ⟨h1, fun a t ht => ⟨h2 a t ht, (hk u a t ht).trans hu.2⟩, h3⟩

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
