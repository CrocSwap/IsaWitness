/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Model.Closure.MK

@[expose] public section

/-! `MemKeep p`: every run of `p` (ok or error) leaves `mem` unchanged. `ClosedMK` (`mkClosed`); register writes keep it.
`#mk_gen root` proves it for every function reachable from `root`, and fails at any memory write. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option Elab.async false
namespace IsaWitness.Std.Kit.Closure.MK
set_option autoImplicit false
open IsaWitness.Std.Kit.Closure (St M)

def fin {ε α : Type} : EStateM.Result ε St α → St
  | .ok _ s => s
  | .error _ s => s

@[irreducible] def MemKeep {α : Type} (p : M α) : Prop := ∀ s : St, (fin (p s)).mem = s.mem

theorem memKeep_iff {α : Type} (p : M α) : MemKeep p ↔ ∀ s : St, (fin (p s)).mem = s.mem := by
  unfold MemKeep; exact Iff.rfl

theorem of_eq {α : Type} (p : M α) (h : ∀ s : St, (fin (p s)).mem = s.mem) : MemKeep p := (memKeep_iff p).2 h

theorem pureK {α : Type} (a : α) : MemKeep (pure a : M α) := of_eq _ (fun _ => rfl)
theorem throwK {α : Type} (e : Sail.Error ArmFull.exception) : MemKeep (EStateM.throw e : M α) := of_eq _ (fun _ => rfl)

theorem bindK {α β : Type} (p : M α) (f : α → M β) (hp : MemKeep p) (hf : ∀ a, MemKeep (f a)) :
    MemKeep (p >>= f) := by
  rw [memKeep_iff] at hp ⊢
  intro s
  have h0 := hp s
  simp only [Bind.bind, EStateM.bind]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; rw [← h0]; exact (memKeep_iff _).1 (hf a) s₁
  | error e s₁ => intro h0; exact h0

theorem tryCatchK {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α) (hp : MemKeep p)
    (hh : ∀ e, MemKeep (h e)) : MemKeep (EStateM.tryCatch p h : M α) := by
  rw [memKeep_iff] at hp ⊢
  intro s
  have h0 := hp s
  simp only [EStateM.tryCatch]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; exact h0
  | error e s₁ => intro h0; rw [← h0]; exact (memKeep_iff _).1 (hh e) s₁

theorem readRegK {α : Type} (r : RegisterRef ArmFull.Regs α) : MemKeep (readReg r : M α) := of_eq _ (fun _ => rfl)
theorem writeRegK {α : Type} (r : RegisterRef Regs α) (v : α) : MemKeep (writeReg r v : M PUnit) :=
  of_eq _ (fun _ => rfl)
theorem logEventK (e : Sail.ConcurrencyInterfaceV1.Event) :
    MemKeep (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) := of_eq _ (fun _ => rfl)
theorem occLabelK (n : Nat) : MemKeep (occLabel n : M ChoiceLabel) := of_eq _ (fun _ => rfl)
theorem chooseAtK (q : Sail.Primitive) (l : ChoiceLabel) :
    MemKeep (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect) := of_eq _ (fun _ => rfl)

theorem readBytesK (n a : Nat) :
    MemKeep (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool)) := by
  refine of_eq _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl

theorem memReadK {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    MemKeep (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindK _ _ (logEventK _) (fun _ => bindK _ _ (readBytesK _ _) (fun r => ?_))
  first | exact pureK _ | (split <;> first | exact pureK _ | exact throwK _)

theorem mkClosed : ClosedMK @MemKeep where
  pure := pureK
  bind := bindK
  throw := throwK
  readReg := readRegK
  logEvent := logEventK
  occLabel := occLabelK
  chooseAt := chooseAtK
  memRead := memReadK
  tryCatch := tryCatchK

macro "mk_free" : tactic => `(tactic| repeat' (first
  | mk_heads IsaWitness.Std.Kit.Closure.MK.mkClosed
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact IsaWitness.Std.Kit.Closure.MK.writeRegK _ _)
  | (ev_head ArmFull.writeReg; exact IsaWitness.Std.Kit.Closure.MK.writeRegK _ _)
  | ev_known IsaWitness.Std.Kit.Closure.MK.MkAuto
  | mk_prims IsaWitness.Std.Kit.Closure.MK.mkClosed
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

macro "#mk_gen " root:ident : command =>
  `(#prop_gen $root IsaWitness.Std.Kit.Closure.MK.MemKeep IsaWitness.Std.Kit.Closure.MK.MkAuto by mk_free)

end IsaWitness.Std.Kit.Closure.MK
