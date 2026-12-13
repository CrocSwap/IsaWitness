/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CSKeep.Tactic

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.UserView.S4Proofs
set_option autoImplicit false
set_option Elab.async false

def TcKeep {α : Type} (m : M α) : Prop :=
  ∀ s, match m s with
    | .ok _ t => t.tags = s.tags ∧ t.choiceState = s.choiceState
    | .error _ t => t.tags = s.tags ∧ t.choiceState = s.choiceState

private theorem tcBind {α β : Type} (p : M α) (f : α → M β) (hp : TcKeep p)
    (hf : ∀ a, TcKeep (f a)) : TcKeep (p >>= f) := by
  intro s
  change match EStateM.bind p f s with | .ok _ t => _ | .error _ t => _
  dsimp only [EStateM.bind]
  have h1 := hp s
  cases hps : p s with
  | error e s1 => rw [hps] at h1; exact h1
  | ok a s1 =>
    rw [hps] at h1
    dsimp only
    have h2 := hf a s1
    cases hfs : f a s1 with
    | error e s2 => rw [hfs] at h2; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    | ok b s2 => rw [hfs] at h2; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem tcReadBytes (n a : Nat) :
    TcKeep (PreSail.readBytes n a : M (BitVec (8 * n) × Option Bool)) := by
  intro s
  rcases PreSail.readBytes_state (ue := ArmFull.exception) n a s with ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; exact ⟨rfl, rfl⟩
  · rw [he]; exact ⟨rfl, rfl⟩

theorem tcWriteReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    TcKeep (writeReg r v : M PUnit) := fun _ => ⟨rfl, rfl⟩

theorem tcClosed : ClosedCS @TcKeep where
  pure _ _ := ⟨rfl, rfl⟩
  bind := tcBind
  throw _ _ := ⟨rfl, rfl⟩
  readReg _ _ := ⟨rfl, rfl⟩
  logEvent _ _ := ⟨rfl, rfl⟩
  occLabel _ _ := ⟨rfl, rfl⟩
  chooseAt _ _ _ := ⟨rfl, rfl⟩
  memRead req := by
    unfold PreSail.sail_mem_read
    exact tcBind _ _ (fun _ => ⟨rfl, rfl⟩) (fun _ =>
      tcBind _ _ (tcReadBytes _ _) (fun _ _ => ⟨rfl, rfl⟩))
  writeByte _ _ _ := ⟨rfl, rfl⟩
  tryCatch p h hp hh s := by
    change match EStateM.tryCatch p h s with | .ok _ t => _ | .error _ t => _
    dsimp only [EStateM.tryCatch]
    have h1 := hp s
    cases hps : p s with
    | ok a s1 => rw [hps] at h1; exact h1
    | error e s1 =>
      rw [hps] at h1
      dsimp only [EStateM.Backtrackable.restore, EStateM.Backtrackable.save,
        EStateM.dummyRestore, EStateM.dummySave]
      have h2 := hh e s1
      cases hhs : h e s1 with
      | ok b s2 => rw [hhs] at h2; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      | error e2 s2 => rw [hhs] at h2; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

set_option hygiene false in
macro "tc_free" : tactic => `(tactic| repeat' (first
  | ev_abs_cs_let_beta
  | cs_heads IsaWitness.Std.UserView.S4Proofs.tcClosed
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
       exact IsaWitness.Std.UserView.S4Proofs.tcWriteReg _ _)
  | (ev_head ArmFull.writeReg; exact IsaWitness.Std.UserView.S4Proofs.tcWriteReg _ _)
  | ev_known_cs_inst IsaWitness.Std.UserView.S4Proofs.TcAuto
  | cs_prims IsaWitness.Std.UserView.S4Proofs.tcClosed
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

end IsaWitness.Std.UserView.S4Proofs
