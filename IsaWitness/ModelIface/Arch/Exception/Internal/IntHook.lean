/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.IntHook
import IsaWitness.ModelIface.Arch.Exception.Defs.IntHook
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntEntries

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The pending-interrupt hook: `TakePendingInterrupts` on AArch64 either takes no interrupt or runs
exactly one of
the six modeled entries (`interruptEntries`), each of which has an entry theorem (`irqEntryV2`,
`fiqEntryV2`,
`pserrorEntry0`, `virqEntry`, `vfiqEntry`, `vseEntry0`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1000000


private theorem same_trans' {a b c : State} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem leadFrom_bind {α β : Type} {s0 t : State} {x : SailM α} {f : α → SailM β} {P : SailM β →
    Prop}
    (hx : Same s0 t → ∃ v, Keeps x t v) (hf : ∀ v t', LeadFrom s0 (f v) t' P) : LeadFrom s0 (x >>=
        f) t P := by
  intro e
  obtain ⟨v, u, hr, h1, h2, h3, h4⟩ := hx e
  obtain ⟨Y, s', hp, hs, hY⟩ := hf v u (same_trans' e ⟨h1, h2, h3, h4⟩)
  exact ⟨Y, s', hp, hs, by simp only [bind, EStateM.bind, hr]; exact hY⟩

theorem leadFrom_bindv {α β : Type} {s0 t : State} {x : SailM α} {f : α → SailM β} {P : SailM β →
    Prop} {v : α}
    (hx : Same s0 t → Keeps x t v) (hf : ∀ t', LeadFrom s0 (f v) t' P) : LeadFrom s0 (x >>= f) t P
        := by
  intro e
  obtain ⟨u, hr, h1, h2, h3, h4⟩ := hx e
  obtain ⟨Y, s', hp, hs, hY⟩ := hf u (same_trans' e ⟨h1, h2, h3, h4⟩)
  exact ⟨Y, s', hp, hs, by simp only [bind, EStateM.bind, hr]; exact hY⟩

theorem draw_keeps (n : Nat) (t : State) : ∃ v, Keeps (do
    let l ← PreSail.occLabel n
    (undefined_bool_at l () : SailM Bool)) t v :=
  keeps_occ_draw n _ (fun l t => ⟨_, rfl⟩) t

theorem leadFrom_refl {α : Type} {s0 t : State} {X : SailM α} {P : SailM α → Prop} (h : P X) :
    LeadFrom s0 X t P :=
  fun e => ⟨X, t, h, e, rfl⟩

theorem interruptHook : InterruptHook := by
  intro req s hA32 hTme hV hP
  suffices H : LeadFrom s (TakePendingInterrupts req) s
      (fun Y => Y = pure false ∨ ∃ E ∈ interruptEntries req.iesb_req, Y = (do E; pure true)) by
    obtain ⟨Y, s', hp, hs, hY⟩ := H ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Y, s', hs, hY, hp⟩
  unfold TakePendingInterrupts
  repeat (refine leadFrom_bind (fun _ => draw_keeps _ _) fun _ _ => ?_)
  refine leadFrom_bindv (fun e => hA32 _ e) fun _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bind (fun e => hV _ _ e) fun w6 _ => ?_
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bind (fun e => hP _ _ e) fun w10 _ => ?_
  generalize (if (!req.take_SE) = true then false else w10.fst) = SE
  generalize (if (!req.take_FIQ) = true then false else w10.2.snd) = FIQ
  generalize (if (!req.take_IRQ) = true then false else w10.2.fst) = IRQ
  generalize (if (!req.take_vSE) = true then false else w6.fst) = vSE
  generalize (if (!req.take_vFIQ) = true then false else w6.2.snd) = vFIQ
  generalize (if (!req.take_vIRQ) = true then false else w6.2.fst) = vIRQ
  cases SE <;> cases FIQ <;> cases IRQ <;> cases vSE <;> cases vFIQ <;> cases vIRQ <;>
    simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, ite_true, ite_false,
      Bool.false_eq_true, pure_bind, bind_assoc]
  all_goals first
    | exact leadFrom_refl (Or.inl rfl)
    | (refine leadFrom_bindv (fun e => hTme _ e) fun _ => ?_
       simp only [ite_true, ite_false, Bool.false_eq_true, pure_bind, bind_assoc]
       exact leadFrom_refl (Or.inr ⟨_, by simp [interruptEntries], rfl⟩))


/-- `interruptHook` in applied form. -/
theorem interruptHook_apply (req : InterruptReq) (s : State)
    (hA32 : ∀ t, Same s t → Keeps (UsingAArch32 ()) t false) (hTme : ∀ t, Same s t → Keeps (HaveTME
        ()) t false)
    (hV : ∀ t m, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedVirtualInterrupts m) t v)
    (hP : ∀ t m, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedPhysicalInterrupts m) t v) :
    ∃ (Y : SailM Bool) (s' : State), Same s s' ∧ TakePendingInterrupts req s = Y s' ∧
      (Y = pure false ∨ ∃ E ∈ interruptEntries req.iesb_req, Y = (do E; pure true)) :=
  interruptHook req s hA32 hTme hV hP

end IsaWitness.Std.Exception
