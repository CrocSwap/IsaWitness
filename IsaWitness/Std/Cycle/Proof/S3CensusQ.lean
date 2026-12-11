/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3El3Traps
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme

/-!
# S3 (c): the census call condition implies `PartTakenQ`

The `CallArgs` census proves `ExcArgsOK` at every call. Its clauses are `PartTakenQ`'s, except that the exception
clause is `ExcOK`, which states the EL3 traps as disjuncts of one condition. `excOK_partTaken` splits it into
`ExcCallPremise ∨ EL3TrapCall`; every other clause is `PartTakenQ`'s by definition, so `callArgs_partTakenQ`
lifts a census proof to `CallArgs PartTakenQ`.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

public theorem excOK_partTaken {u : State} {e : Exc} (h : ExcOK u.regs e) :
    ExcCallPremise u e ∨ EL3TrapCall u e := by
  cases e with
  | fpAccessTrap el =>
    rcases h with h | ⟨h3, h⟩
    · exact .inl h
    · exact .inr ⟨h3, h⟩
  | systemAccessTrap el ec => exact .inl h
  | takeException el rec ret off =>
    obtain ⟨ht, hk, hp, hf, hw⟩ := h
    rcases ht with ht | ⟨h3, hv⟩ | ⟨h3, ha⟩
    · exact .inl ⟨ht, hk, hp, hf, hw⟩
    · exact .inr ⟨h3, .inl hv, hk, hp, hf, hw⟩
    · exact .inr ⟨h3, .inr ha, hk, hp, hf, hw⟩
  | alignmentAbort va acc => exact .inl h
  | _ => exact .inl trivial


/-- **Census condition to `PartTakenQ`**, call by call: off the exception clause `ExcArgsOK` is `PartTakenQ` by
definition (cleanup 1.4); on it `excOK_partTaken` gives the two-way split. -/
public theorem excArgsOK_partTakenQ {α : Type} {u : State} {c : Call α} (h : ExcArgsOK u c) : PartTakenQ u c := by
  cases c with
  | exc e => exact (excOK_partTaken h).imp_right Or.inl
  | _ => exact h

/-- `CallArgs` is monotone in the call condition. -/
public theorem callArgs_mapQ {Q Q' : ∀ {α : Type}, State → Call α → Prop}
    (hQ : ∀ {α : Type} (s : State) (c : Call α), Q s c → Q' s c) :
    ∀ {p : Prog} {G : Regs → Prop}, p.CallArgs Q G → p.CallArgs Q' G
  | .done, _, _ => by simp only [Prog.CallArgs]
  | .setRegs _ _ _ _, _, h => by simp only [Prog.CallArgs] at h ⊢; exact callArgs_mapQ hQ h
  | .bump _ _, _, h => by simp only [Prog.CallArgs] at h ⊢; exact callArgs_mapQ hQ h
  | .skip _ _, _, h => by simp only [Prog.CallArgs] at h ⊢; exact callArgs_mapQ hQ h
  | .peek _ _, _, h => by simp only [Prog.CallArgs] at h ⊢; exact fun v => callArgs_mapQ hQ (h v)
  | .choose _ _ _, _, h => by simp only [Prog.CallArgs] at h ⊢; exact fun v => callArgs_mapQ hQ (h v)
  | .test _ _ _, _, h => by
    simp only [Prog.CallArgs] at h ⊢; exact ⟨callArgs_mapQ hQ h.1, callArgs_mapQ hQ h.2⟩
  | .call _ _, _, h => by
    simp only [Prog.CallArgs] at h ⊢
    exact ⟨fun s hs => hQ _ _ (h.1 s hs), fun v => callArgs_mapQ hQ (h.2 v)⟩
  | .raise _, _, _ => by simp only [Prog.CallArgs]


/-- The census lifted along a program: `CallArgs ExcArgsOK` gives `CallArgs PartTakenQ`. -/
public theorem callArgs_partTakenQ {G : Regs → Prop} {p : Prog} (h : p.CallArgs ExcArgsOK G) :
    p.CallArgs PartTakenQ G :=
  callArgs_mapQ (fun _ _ hq => excArgsOK_partTakenQ hq) h

end IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
