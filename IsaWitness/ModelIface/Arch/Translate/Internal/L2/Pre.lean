module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.VARange

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-! # L2: `AArch64_S1Translate` before the walk loop

The TxSZ checks pass and leave the parameters unchanged, the VA range and E0PD checks are the
spec's, and the
TME / SVE no-fault checks are dead for a plain access. -/

variable {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}

/-- The run's parameters agree with `cfgAt`'s on the fields the pre-walk checks read. -/
theorem L4Hyp.pre (H : L4Hyp s s0 va c wp0 w) :
    w.tgx = wp0.tgx ∧ w.txsz = wp0.txsz ∧ w.tbi = wp0.tbi ∧ w.tbid = wp0.tbid ∧ w.e0pd = wp0.e0pd ∧
      w.d128 = wp0.d128 ∧ w.ds = wp0.ds ∧ w.mtx = wp0.mtx := by
  have hp := H.proj
  simp only [wpProj, Prod.mk.injEq] at hp
  obtain ⟨p1, p2, p3, p4, p5, -, -, -, -, -, -, -, p13, p14, -, -, p17, -, -⟩ := hp
  exact ⟨p1, p2, p3, p4, p5, p13, p14, p17⟩

theorem minTxSZ_det (r : Regime) (d ds : BitVec 1) (tg : TGx) (s0 : State) :
    DetH (AArch64_S1MinTxSZ r d ds tg) (AArch64_S1MinTxSZ r d ds tg) s0 (fun a b => a = b) := by
  unfold AArch64_S1MinTxSZ; det_tac

theorem maxTxSZ_det (tg : TGx) (s0 : State) :
    DetH (AArch64_MaxTxSZ tg) (AArch64_MaxTxSZ tg) s0 (fun a b => a = b) := by
  unfold AArch64_MaxTxSZ; det_tac

theorem txsz_eval (H : L4Hyp s s0 va c wp0 w) : ∃ mn mx : Int,
    EvalTo (AArch64_S1MinTxSZ c.regime w.d128 w.ds w.tgx) s0 mn ∧ EvalTo (AArch64_MaxTxSZ w.tgx) s0
        mx ∧
      mn ≤ (w.txsz.toNat : Int) ∧ (w.txsz.toNat : Int) ≤ mx := by
  obtain ⟨mn, mx, h1, h2, h3, h4⟩ := H.facts.txsz
  obtain ⟨e1, e2, -, -, -, e6, e7, -⟩ := H.pre
  rw [e1, e2, e6, e7]
  exact ⟨mn, mx, EvalTo.ofDetH (minTxSZ_det _ _ _ _ s0) h1 H.regs, EvalTo.ofDetH (maxTxSZ_det _ s0)
      h2 H.regs, h3, h4⟩

theorem txszFaults_eval (H : L4Hyp s s0 va c wp0 w) : EvalTo (AArch64_S1TxSZFaults c.regime w) s0
    false := by
  obtain ⟨mn, mx, h1, h2, h3, h4⟩ := txsz_eval H
  unfold AArch64_S1TxSZFaults
  refine EvalTo.bind h1 (EvalTo.bind h2 ?_)
  have n1 : ¬ ((w.txsz.toNat : Int) < mn) := by omega
  have n2 : ¬ ((w.txsz.toNat : Int) > mx) := by omega
  simp only [n1, n2, decide_false, Bool.false_eq_true, ite_false]
  exact EvalTo.pure _

/-- The TxSZ clamp leaves the parameters unchanged. -/
theorem txsz_clamp (w : S1TTWParams) (mn mx : Int) (h3 : mn ≤ (w.txsz.toNat : Int)) (h4 :
    (w.txsz.toNat : Int) ≤ mx)
    {α : Type} (a b : α) (k : α) :
    (if (decide ((w.txsz.toNat : Int) < mn)) = true then a else
        if (decide ((w.txsz.toNat : Int) > mx)) = true then b
      else k) = k := by
  have n1 : ¬ ((w.txsz.toNat : Int) < mn) := by omega
  have n2 : ¬ ((w.txsz.toNat : Int) > mx) := by omega
  simp only [n1, n2, decide_false, Bool.false_eq_true, ite_false]

/-- The model's VA range check, for the run's parameters, is the spec's. -/
theorem L4Hyp.vaOOR (H : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (aligned : Bool) :
    AArch64_VAIsOutOfRange va acc.acctype c.regime w = c.vaOutOfRange (accessOf acc aligned) va :=
        by
  obtain ⟨-, e2, e3, e4, -, -, -, e8⟩ := H.pre
  have hz := H.facts.zero
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  have hU : HasUnprivileged c.regime = true := by
    have := H.facts.v1; revert this; cases c.regime <;> decide
  refine vaOOR_eq c w c.regime hU (e8.trans hz.1.1.2) ?_ ?_ ?_ acc aligned va
  · rw [e3]; exact H.facts.tbi
  · rw [e4]; exact H.facts.tbid
  · rw [e2]; exact H.facts.txszEq

theorem L4Hyp.e0pd (H : L4Hyp s s0 va c wp0 w) : (w.e0pd == 1#1) = c.e0pd := by
  rw [H.pre.2.2.2.2.1, H.facts.e0pd]

end IsaWitness.Std.Translate.Proof
