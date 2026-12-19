/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePairDefs

public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Prog Form State Undef UserReady btiFault featureAt)
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface LdstKit
set_option autoImplicit false
noncomputable section


@[simp] theorem advRegs (ks : List Nat) (s : State) : (advance ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

@[simp] theorem advEvents (ks : List Nat) (s : State) : (advance ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

private theorem skips (ks : List Nat) (s : State) :
    Std.skipSites ks s = .ok () (advance ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

theorem skipRun (sites : Regs → List Nat) (p : Prog) (s : State) :
    (Prog.skip sites p).run s = p.run (advance (sites s.regs) s) := by
  change (Std.skipSites (sites s.regs) >>= fun _ => p.run) s = _
  simp only [bind, EStateM.bind, skips]

theorem testRun (c : State → Bool) (p q : Prog) (s : State) :
    (Prog.test c p q).run s = if c s then p.run s else q.run s := by
  change (if c s then p.run else q.run) s = _
  split <;> rfl

theorem bumpRun (k : Nat) (p : Prog) (s : State) :
    (Prog.bump k p).run s = p.run (advance [k] s) := rfl

theorem peekRun {α : Type} (g : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek g k).run s = (k (g s.regs)).run s := rfl

private theorem chooseRun (s : State) (D : AccessDescriptor) (h : draw s D)
    (k : Std.ModelGen.AccessDescriptor.ty → Prog) :
    (Prog.choose 769 (Undef.model .AccessDescriptor) k).run s =
      (k D).run (advance [769] s) := by
  unfold draw at h
  change (match (Undef.model .AccessDescriptor).run (.occ 769 (s.choiceOcc.getD 769 0))
      (advance [769] s) with
    | .ok a t => (k a).run t
    | .error e t => .error e t) = _
  rw [h]

theorem accessRun (rn : BitVec 5) (tc : Bool) (s : State) (D : AccessDescriptor)
    (hd : draw s D) (sp : rn.toNat = 31 → spBad s.regs = false)
    (k : AccessDescriptor → BitVec 64 → Prog) :
    (Mem.accGPRProg .MemOp_STORE false false tc (fun a => baseProg rn (k a))).run s =
      (k (descriptor tc D s) (base rn s)).run (front rn s) := by
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [chooseRun s D hd, skipRun, peekRun]
  unfold IsaWitness.Forms.Impl.LdstKit.baseProg front base descriptor
  by_cases eq : rn.toNat = 31
  · simp only [eq, ↓reduceIte, spCheckProg, bumpRun, skipRun, testRun, advRegs, sp eq,
      Bool.false_eq_true, peekRun]
  · simp only [eq, ↓reduceIte, peekRun, advRegs]

end
end IsaWitness.Release.TwoRun.Store
