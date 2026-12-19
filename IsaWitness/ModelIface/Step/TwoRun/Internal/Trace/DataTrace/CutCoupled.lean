/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CallLogs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
noncomputable def writeLogR (H : Handler) (W : WriteFnR) : Prog → State → List (BitVec 64 × BitVec
  8)
  | .done, _ => []
  | .setRegs g _ k, s => writeLogR H W k { s with regs := g s s.regs }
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

noncomputable def CutCoupled (H : Handler) (A : AccFnR) (W : WriteFnR) : Prog → State → State → Prop
  | .done, _, _ => True
  | .setRegs g _ k, s, f =>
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

end IsaWitness.Std.Leak
