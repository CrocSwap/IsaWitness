/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.NoUser

/-! # Leaf laws for the `NoUserFix` walker (D812 / decision 235)

Proved `NoUserBut` facts for primitives the `NoUser` walker cannot read: byte reads
(`.OutOfMemoryRange`), `List.forM` (byte writes), and `sailThrow` at an early-return block type. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.ModelIface.Core.Tools.NoUserLeaf
set_option autoImplicit false
public section

theorem nu_readByte {P : ArmFull.exception → Prop} {Regs : Type} {c : ChoiceSource} [Arch]
    (addr : Nat) :
    NoUserBut P (PreSail.readByte addr : PreSailM Regs c ArmFull.exception (BitVec 8)) := by
  intro s e t h
  unfold PreSail.readByte at h
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h
  cases hm : s.mem[addr]? <;>
    simp [hm, EStateM.bind, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw,
      EStateM.throw] at h

theorem nu_readBytes {P : ArmFull.exception → Prop} {Regs : Type} {c : ChoiceSource} [Arch] :
    ∀ (n addr : Nat), NoUserBut P (PreSail.readBytes n addr : PreSailM Regs c ArmFull.exception _)
  | 0, _ => by intro s e t h; simp [PreSail.readBytes, pure, EStateM.pure] at h
  | 1, addr => by
    intro s e t h
    unfold PreSail.readBytes at h
    simp only [bind, EStateM.bind] at h
    cases hb : (PreSail.readByte addr : PreSailM Regs c ArmFull.exception _) s with
    | ok v u => simp [hb, pure, EStateM.pure] at h
    | error e2 u =>
      rw [hb] at h; injection h with h1 h2; subst h1; exact nu_readByte addr s e u hb
  | n + 2, addr => by
    intro s e t h
    unfold PreSail.readBytes at h
    simp only [bind, EStateM.bind] at h
    cases hb : (PreSail.readByte addr : PreSailM Regs c ArmFull.exception _) s with
    | error e2 u =>
      rw [hb] at h; injection h with h1 h2; subst h1; exact nu_readByte addr s e u hb
    | ok v u =>
      rw [hb] at h
      dsimp only at h
      cases hr : (PreSail.readBytes (n + 1) (addr + 1) : PreSailM Regs c ArmFull.exception _) u with
      | error e3 w =>
        rw [hr] at h; injection h with h1 h2; subst h1
        exact nu_readBytes (n + 1) (addr + 1) u e w hr
      | ok r w => rw [hr] at h; simp [pure, EStateM.pure] at h

theorem nu_forM {P : ArmFull.exception → Prop} {σ α : Type} (l : List α)
    (f : α → EStateM (Sail.Error ArmFull.exception) σ PUnit) (hf : ∀ a, NoUserBut P (f a)) :
    NoUserBut P (l.forM f) := by
  induction l with
  | nil => intro s e t h; simp [List.forM, pure, EStateM.pure] at h
  | cons a l ih =>
    show NoUserBut P (EStateM.bind (f a) fun _ => l.forM f)
    exact nu_bind _ _ (hf a) (fun _ => ih)

/-- A `sailThrow` used directly at an early-return block type (value type `Except (EE γ) β`). -/
theorem e_sailThrow {P : ArmFull.exception → Prop} {γ β : Type} (u : ArmFull.exception)
    (hx : NoUserBut P (ArmFull.sailThrow (α := Except (EE γ) β) u)) :
    NoUserEBut
      (σ := Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
        Sail.ConcurrencyInterfaceV1.oracleChoiceSource)
      (γ := γ) (β := β) P (ArmFull.sailThrow u) :=
  ⟨hx, fun s e t h => by simp [ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw] at h⟩

end
end IsaWitness.ModelIface.Core.Tools.NoUserLeaf
