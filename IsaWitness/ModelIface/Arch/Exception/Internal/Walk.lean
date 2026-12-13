/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Walk
import IsaWitness.ModelIface.Arch.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Exception.Internal.Svc

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Root-relative `Keeps` / `Lead` combinators: every continuation receives `Same r t` against a
fixed root
state `r`, so model queries stated as `∀ t, Same r t → Keeps x t v` apply directly at every step. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
theorem same_refl' (a : State) : Same a a := ⟨rfl, rfl, rfl, rfl⟩




theorem same_trans' {a b c : State} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem kr {α β : Type} {r u : State} {x : SailM α} {f : α → SailM β} {v : α} {w : β}
    (hr : Same r u) (hx : RQ r x v) (hf : ∀ t, Same r t → Keeps (f v) t w) : Keeps (x >>= f) u w :=
  keeps_bindv (hx u hr) fun t e => hf t (same_trans' hr e)

theorem kr_ex {α β : Type} {r u : State} {x : SailM α} {f : α → SailM β} {w : β}
    (hr : Same r u) (hx : ∃ v, Keeps x u v) (hf : ∀ v t, Same r t → Keeps (f v) t w) : Keeps (x >>=
        f) u w :=
  keeps_bind hx fun v t e => hf v t (same_trans' hr e)

theorem lr {α : Type} {r u : State} {x : SailM α} {f : α → SailM Unit} {v : α} {P : SailM Unit →
    Prop}
    (hr : Same r u) (hx : RQ r x v) (hf : ∀ t, Same r t → Lead (f v) t P) : Lead (x >>= f) u P :=
  lead_bindv (hx u hr) fun t e => hf t (same_trans' hr e)

theorem lr_ex {α : Type} {r u : State} {x : SailM α} {f : α → SailM Unit} {P : SailM Unit → Prop}
    (hr : Same r u) (hx : ∃ v, Keeps x u v) (hf : ∀ v t, Same r t → Lead (f v) t P) : Lead (x >>= f)
        u P :=
  lead_bind hx fun v t e => hf v t (same_trans' hr e)

theorem lr_keep {α : Type} {r u : State} {x : SailM α} {f : α → SailM Unit} {v : α} {P : SailM Unit
    → Prop}
    (hr : Same r u) (hx : Keeps x u v) (hf : ∀ t, Same r t → Lead (f v) t P) : Lead (x >>= f) u P :=
  lead_bindv hx fun t e => hf t (same_trans' hr e)

theorem rq_pure {α : Type} (r : State) (v : α) : RQ r (pure v : SailM α) v := fun t _ =>
    keeps_pure v t

theorem rq_read_pstate (r : State) : RQ r (readReg Register.PSTATE) r.regs.PSTATE :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
theorem rq_read_hcr (r : State) : RQ r (readReg Register.HCR_EL2) (Register.HCR_EL2.get r.regs) :=
  fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩

/-- A draw keeps the root class. -/
theorem draw_ex {α : Type} (n : Nat) (d : ChoiceLabel → SailM α)
    (hd : ∀ l (t : State), ∃ v, d l t = .ok v t) (u : State) :
    ∃ v, Keeps (do let l ← PreSail.occLabel n; d l) u v := keeps_occ_draw n d hd u

end IsaWitness.Std.Exception
