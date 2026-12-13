/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

/-!
# The two VA halves share the stage 1 walk controls

`AArch64_S1TTWParamsEL10` / `…EL20` compute `ee`, `ha`, `hd` from `SCTLR_ELx`, `TCR_ELx` (and
`HCR_EL2.E2H`) and
FEAT_HAFDBS only, in either VA half; the configurations `cfgAt` selects for two VAs of one state
therefore agree on
them, and on the regime, which does not depend on the VA.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false


/-!
## OkR: one-run postconditions of register-only model code, from fixed registers

`OkR m s0 P`: every successful run of `m` from a state with `s0`'s registers keeps the registers and
returns a value
satisfying `P`. Unlike the two-run `DetH`, values read along the run stay available to the
postcondition. `okr_tac`
steps binds, branches and register reads; opaque model calls are framed by `det_tac` or valued by an
`EvalTo`
hypothesis; branch blocks of walk-parameter type carry an invariant (the controls `ee`, `ha`, `hd`
unchanged).
-/

omit hMF in
def OkR {α : Type} (m : SailM α) (s0 : State) (P : α → Prop) : Prop :=
  ∀ t v u, t.regs = s0.regs → m t = .ok v u → u.regs = s0.regs ∧ P v

theorem OkR.pure {α : Type} {v : α} {s0 : State} {P : α → Prop} (h : P v) : OkR (Pure.pure v
    : SailM α) s0 P := by
  intro t w u ht hr; cases hr; exact ⟨ht, h⟩

theorem OkR.bind {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} {Q : α → Prop} {P
    : β → Prop}
    (hx : OkR x s0 Q) (hf : ∀ a, Q a → OkR (f a) s0 P) : OkR (x >>= f) s0 P := by
  intro t v u ht hr
  simp only [Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i a s1 h1
    obtain ⟨hs1, hq⟩ := hx _ _ _ ht h1
    exact hf a hq _ _ _ hs1 hr
  · cases hr

theorem OkR.ite {α : Type} {c : Prop} [Decidable c] {x y : SailM α} {s0 : State} {P : α →
    Prop}
    (hx : c → OkR x s0 P) (hy : ¬c → OkR y s0 P) : OkR (if c then x else y) s0 P := by
  by_cases h : c
  · simp only [h, ite_true]; exact hx h
  · simp only [h, ite_false]; exact hy h

theorem OkR.bindAssoc {α β γ : Type} {x : SailM α} {g : α → SailM β} {f : β → SailM γ} {s0 :
    State}
    {P : γ → Prop} (h : OkR (x >>= fun a => g a >>= f) s0 P) : OkR ((x >>= g) >>= f) s0 P := by
  simpa only [bind_assoc] using h

theorem OkR.pureBind {α β : Type} {v : α} {f : α → SailM β} {s0 : State} {P : β → Prop}
    (h : OkR (f v) s0 P) : OkR (Pure.pure v >>= f) s0 P := h

theorem OkR.readReg {α : Type} (r : RegisterRef Regs α) {s0 : State} :
    OkR (PreSail.readReg r : SailM α) s0 (· = r.get s0.regs) := by
  intro t v u ht hr
  obtain ⟨u', h1, g⟩ := EvalTo.readReg r (s0 := s0) t ht
  rw [h1] at hr; cases hr; exact ⟨g.1.trans ht, rfl⟩

theorem OkR.ofEvalTo {α : Type} {x : SailM α} {s0 : State} {v : α} (h : EvalTo x s0 v) : OkR
    x s0 (· = v) := by
  intro t w u ht hr
  obtain ⟨u', h1, g⟩ := h t ht
  rw [h1] at hr; cases hr; exact ⟨g.1.trans ht, rfl⟩

theorem OkR.ofDetH {α : Type} {x : SailM α} {s0 : State} {R : α → α → Prop} (h : DetH x x s0
    R) :
    OkR x s0 (fun _ => True) := by
  intro t v u ht hr
  rcases h t t ht ht with ⟨v1, u1, -, -, h1, -, g, -⟩ | ⟨e, u1, -, -, h1, -⟩
  · rw [h1] at hr; cases hr; exact ⟨g.1.trans ht, trivial⟩
  · rw [h1] at hr; cases hr

theorem OkR.mono {α : Type} {x : SailM α} {s0 : State} {P Q : α → Prop} (h : OkR x s0 P)
    (hPQ : ∀ a, P a → Q a) :
    OkR x s0 Q := fun t v u ht hr => let r := h t v u ht hr; ⟨r.1, hPQ _ r.2⟩

theorem OkR.runVal {α : Type} {m : SailM α} {s0 s : State} {P : α → Prop} (h : OkR m s0 P)
    {v : α}
    (hv : runVal m s = some v) (hs : s.regs = s0.regs) : P v := by
  unfold IsaWitness.Std.Translate.runVal at hv
  split at hv
  · rename_i w u hr; cases hv; exact (h _ _ _ hs hr).2
  · cases hv


end IsaWitness.Std.ArchFacts
