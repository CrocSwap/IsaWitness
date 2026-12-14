/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorOrderComb
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureAccess.Defs

@[expose] public noncomputable section

/-! # L6 Lane L5B (`M3`): `BranchTail` — call-free, raise-free exit tail programs (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

/-- A call-free, raise-free, choice-free program tail that always terminates with `.ok ()`. -/
inductive BranchTail : Prog → Prop
  | done : BranchTail .done
  | write {g : State → Regs → Regs} {fp : Footprint} {k : Prog} :
      BranchTail k → BranchTail (.setRegs g fp k)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} :
      (∀ a, BranchTail (k a)) → BranchTail (.peek f k)
  | test {f : State → Bool} {t e : Prog} :
      BranchTail t → BranchTail e → BranchTail (.test f t e)

theorem BranchTail.run_ok {p : Prog} (h : BranchTail p) (s : State) :
    ∃ t, p.run s = .ok () t := by
  induction h generalizing s with
  | done => exact ⟨s, rfl⟩
  | write _ ih => exact ih _
  | peek _ ih => exact ih _ _
  | @test f t1 e1 _ _ iht ihe =>
    simp only [Prog.run, bind, EStateM.bind, get, MonadState.get, getThe,
      MonadStateOf.get, EStateM.get]
    cases hf : f s
    · simpa [hf] using ihe s
    · simpa [hf] using iht s

theorem BranchTail.calls_nil {p : Prog} (h : BranchTail p) : p.Calls [] := by
  induction h with
  | done => exact .done
  | write _ ih => exact .setRegs ih
  | peek _ ih => exact .peek ih
  | test _ _ iht ihe => exact .test iht ihe

theorem BranchTail.raises_nil {p : Prog} (h : BranchTail p) : p.Raises [] := by
  induction h with
  | done => exact .done
  | write _ ih => exact .setRegs ih
  | peek _ ih => exact .peek ih
  | test _ _ iht ihe => exact .test iht ihe

theorem BranchTail.drawsSafe {p : Prog} (h : BranchTail p) : p.DrawsSafe := by
  induction h with
  | done => trivial
  | write _ ih => exact ih
  | peek _ ih => exact ih
  | test _ _ iht ihe => exact ⟨iht, ihe⟩

theorem BranchTail.errorOrder {p : Prog} (h : BranchTail p) : ErrorOrder p := by
  induction h with
  | done => trivial
  | write h' _ => exact Or.inr ⟨h'.calls_nil, h'.raises_nil⟩
  | peek _ ih => exact ih
  | test _ _ iht ihe => exact ⟨iht, ihe⟩

theorem BranchTail.thenProg {p q : Prog} (hp : BranchTail p) (hq : BranchTail q) :
    BranchTail (p.thenProg q) := by
  induction hp with
  | done => exact hq
  | write _ ih => exact .write ih
  | peek _ ih => exact .peek fun a => ih a
  | test _ _ iht ihe => exact .test iht ihe

theorem BranchTail.writeBase (rn : BitVec 5) (a : BitVec 64) :
    BranchTail (LdstKit.writeBaseProg rn a) := by
  unfold LdstKit.writeBaseProg
  split <;> exact .write .done

theorem BranchTail.post (rn rm : BitVec 5) (base off : BitVec 64) :
    BranchTail (LdstKit.postProg rn rm base off) := by
  unfold LdstKit.postProg
  split
  · exact BranchTail.writeBase rn (base + off)
  · exact .peek fun off' => BranchTail.writeBase rn (base + off')

theorem BranchTail.speTail : BranchTail LdstKit.speSIMDFPTail := by
  unfold LdstKit.speSIMDFPTail
  exact .test (.write .done) .done

theorem BranchTail.structureExitProg (rn : BitVec 5) (post : Option (BitVec 5))
    (base off : BitVec 64) : BranchTail (LdstKit.structureExitProg rn post base off) := by
  cases post with
  | none => exact BranchTail.speTail
  | some rm => exact BranchTail.speTail.thenProg (BranchTail.post rn rm base off)

end IsaWitness.Cycle.Proof.L6.L5B
