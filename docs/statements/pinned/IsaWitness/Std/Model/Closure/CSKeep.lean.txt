/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Model.Closure.CSKeep.Defs
import all IsaWitness.Std.Model.Closure.CSKeep.Defs
public import IsaWitness.Std.Model.Closure.CS

public section

/-!
# `choiceState` is unchanged by every choose-free Sail program

`CsKeep p`: every run of `p` (ok or error) ends in a state with the same `choiceState`. It is `ClosedCS`
(`csClosed`): `chooseAt` only READS `choiceState`, `occLabel` writes `choiceOcc` only, and register / memory /
event writes leave it alone. It is NOT `Closed`: `PreSail.choose` advances `choiceState` (`nextState`), so the
generator `#cs_gen` fails at any function whose call graph reaches the anonymous `choose`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure.CS
set_option autoImplicit false

open IsaWitness.Std.Kit.Closure (St M)

theorem csKeep_iff {α : Type} (p : M α) : CsKeep p ↔ ∀ s : St, (fin (p s)).choiceState = s.choiceState := by
  unfold CsKeep; exact Iff.rfl

theorem of_eq {α : Type} (p : M α) (h : ∀ s : St, (fin (p s)).choiceState = s.choiceState) : CsKeep p :=
  (csKeep_iff p).2 h

theorem pureK {α : Type} (a : α) : CsKeep (pure a : M α) := of_eq _ (fun _ => rfl)

theorem throwK {α : Type} (e : Sail.Error ArmFull.exception) : CsKeep (EStateM.throw e : M α) :=
  of_eq _ (fun _ => rfl)

theorem bindK {α β : Type} (p : M α) (f : α → M β) (hp : CsKeep p) (hf : ∀ a, CsKeep (f a)) :
    CsKeep (p >>= f) := by
  rw [csKeep_iff] at hp ⊢
  intro s
  have h0 := hp s
  simp only [Bind.bind, EStateM.bind]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; rw [← h0]; exact (csKeep_iff _).1 (hf a) s₁
  | error e s₁ => intro h0; exact h0

theorem tryCatchK {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α) (hp : CsKeep p)
    (hh : ∀ e, CsKeep (h e)) : CsKeep (EStateM.tryCatch p h : M α) := by
  rw [csKeep_iff] at hp ⊢
  intro s
  have h0 := hp s
  simp only [EStateM.tryCatch]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; exact h0
  | error e s₁ => intro h0; rw [← h0]; exact (csKeep_iff _).1 (hh e) s₁

theorem readRegK {α : Type} (r : RegisterRef ArmFull.Regs α) : CsKeep (readReg r : M α) :=
  of_eq _ (fun _ => rfl)

theorem writeRegK {α : Type} (r : RegisterRef Regs α) (v : α) : CsKeep (writeReg r v : M PUnit) :=
  of_eq _ (fun _ => rfl)

theorem logEventK (e : Sail.ConcurrencyInterfaceV1.Event) :
    CsKeep (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) := of_eq _ (fun _ => rfl)

theorem occLabelK (n : Nat) : CsKeep (occLabel n : M ChoiceLabel) := of_eq _ (fun _ => rfl)

theorem chooseAtK (q : Sail.Primitive) (l : ChoiceLabel) :
    CsKeep (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect) := of_eq _ (fun _ => rfl)

theorem writeByteK (a : Nat) (v : BitVec 8) :
    CsKeep (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit) := of_eq _ (fun _ => rfl)

theorem readByteK (a : Nat) : CsKeep (Sail.ConcurrencyInterfaceV1.PreSail.readByte a : M (BitVec 8)) := by
  refine of_eq _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readByte_state (ue := ArmFull.exception) a s with ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl

theorem readBytesK (n a : Nat) :
    CsKeep (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool)) := by
  refine of_eq _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl

theorem memReadK {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    CsKeep (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindK _ _ (logEventK _) (fun _ => bindK _ _ (readBytesK _ _) (fun r => ?_))
  first | exact pureK _ | (split <;> first | exact pureK _ | exact throwK _)

theorem csClosed : ClosedCS @CsKeep where
  pure := pureK
  bind := bindK
  throw := throwK
  readReg := readRegK
  logEvent := logEventK
  occLabel := occLabelK
  chooseAt := chooseAtK
  memRead := memReadK
  writeByte := writeByteK
  tryCatch := tryCatchK

/-- Close a `CsKeep` goal over the ArmFull constructs, primitives (no `choose`) and generated callee lemmas. -/
macro "cs_free" : tactic => `(tactic| repeat' (first
  | cs_heads IsaWitness.Std.Kit.Closure.CS.csClosed
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact IsaWitness.Std.Kit.Closure.CS.writeRegK _ _)
  | (ev_head ArmFull.writeReg; exact IsaWitness.Std.Kit.Closure.CS.writeRegK _ _)
  | ev_known IsaWitness.Std.Kit.Closure.CS.CsAuto
  | cs_prims IsaWitness.Std.Kit.Closure.CS.csClosed
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

/-- `CsAuto.f : ∀ xs, CsKeep (f xs)` for every monadic Sail function reachable from `root`. -/
macro "#cs_gen " root:ident : command =>
  `(#prop_gen $root IsaWitness.Std.Kit.Closure.CS.CsKeep IsaWitness.Std.Kit.Closure.CS.CsAuto by cs_free)

/-- `#cs_gen` over positions `[lo, hi)` of the callee-first order. -/
macro "#cs_gen_slice " root:ident lo:num hi:num : command =>
  `(#prop_gen_slice $root IsaWitness.Std.Kit.Closure.CS.CsKeep IsaWitness.Std.Kit.Closure.CS.CsAuto $lo $hi by cs_free)

/-- Part `part` of stage `stage` of `#prop_gen_plan root small big` for `CsKeep` (parallel generation). -/
macro "#cs_gen_stage " root:ident small:num big:num stage:num part:num : command =>
  `(#prop_gen_stage $root IsaWitness.Std.Kit.Closure.CS.CsKeep IsaWitness.Std.Kit.Closure.CS.CsAuto $small $big $stage $part by cs_free)


end IsaWitness.Std.Kit.Closure.CS
