/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.FaultCutCompose
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1R
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

/-- Per-call write bytes of the flat execution, including values and multiplicity. -/
abbrev WriteFnR := ∀ {α : Type}, Regs → Call α → α → List (BitVec 64 × BitVec 8)

noncomputable def writeLogR (H : Handler) (W : WriteFnR) : Prog → State → List
    (BitVec 64 × BitVec 8)
  | .done, _ => []
  | .setRegs g _ _ k, s => writeLogR H W k { s with regs := g s s.regs }
  | .bump site k, s => writeLogR H W k (bumpState site s)
  | .skip ks k, s => writeLogR H W k (skipState (ks s.regs) s)
  | .peek f k, s => writeLogR H W (k (f s.regs)) s
  | .choose site u k, s =>
    match u.run (nextLabel site s) (bumpState site s) with
    | .ok v t => writeLogR H W (k v) t
    | .error _ _ => []
  | .test c t e, s => if c s then writeLogR H W t s else writeLogR H W e s
  | .call c k, s =>
    match H (c s) s with
    | .ok v t => W s.regs (c s) v ++ writeLogR H W (k v) t
    | .error _ _ => []
  | .raise _, _ => []

/-- The real result selects the full log or a strict byte prefix. Committed writes
are a prefix of the same flat execution's ordered write list. -/
def OrderedCut (s : State) (r : EStateM.Result (Sail.Error exception) State Unit)
    (L : List (Bool × BitVec 64 × Nat)) (ws : List (BitVec 64 × BitVec 8)) : Prop :=
  match r with
  | .ok _ t => MemDoneCut s t L ws
  | .error e t => e = .User (.Error_ExceptionTaken ()) ∧
      ∃ n wr, MemAbortCut s t L n wr ∧ wr <+: ws

/-- Real and flat execution choose the same continuations up to the fault.
An abort uses the flat call's result to describe the whole access. -/
noncomputable def CutCoupled (H : Handler) (A : AccFnR) (W : WriteFnR) : Prog → State → State → Prop
  | .done, _, _ => True
  | .setRegs g _ _ k, s, f =>
    MemDoneCut s { s with regs := g s s.regs } [] [] ∧
    CutCoupled H A W k { s with regs := g s s.regs } { f with regs := g f f.regs }
  | .bump site k, s, f =>
    MemDoneCut s (bumpState site s) [] [] ∧ CutCoupled H A W k (bumpState site s) (bumpState site f)
  | .skip ks k, s, f =>
    MemDoneCut s (skipState (ks s.regs) s) [] [] ∧
    CutCoupled H A W k (skipState (ks s.regs) s) (skipState (ks f.regs) f)
  | .peek g k, s, f => g s.regs = g f.regs ∧ CutCoupled H A W (k (g s.regs)) s f
  | .choose site u k, s, f =>
    ∃ v t g, u.run (nextLabel site s) (bumpState site s) = .ok v t ∧
      u.run (nextLabel site f) (bumpState site f) = .ok v g ∧
      MemDoneCut s t [] [] ∧ CutCoupled H A W (k v) t g
  | .test c t e, s, f => c s = c f ∧
    (if c s then CutCoupled H A W t s f else CutCoupled H A W e s f)
  | .call c k, s, f =>
    ∃ v g, H (c f) f = .ok v g ∧
      ((∃ t, (c s).run s = .ok v t ∧ MemDoneCut s t (A f.regs (c f) v) (W f.regs (c f) v) ∧
        CutCoupled H A W (k v) t g) ∨
       ∃ t n wr, (c s).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
         MemAbortCut s t (A f.regs (c f) v) n wr ∧ wr <+: W f.regs (c f) v)
  | .raise _, _, _ => False

end
end IsaWitness.Std.Leak
