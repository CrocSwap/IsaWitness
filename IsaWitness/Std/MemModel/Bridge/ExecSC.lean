/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Trace
public import IsaWitness.Std.MemModel.Bridge.ExecRead
public section
/-!
# B3c: a consistent execution of a hardware run reads the replay values

`obs_eq_replay`: if `ex` realizes the hardware run `x` (`RealizesTrace`) and is
`Cat.Consistent v`, then every observed read byte is the replay value: the byte of `x.mem` with
the earlier logged writes replayed, i.e. what Sail's read returns there (`read_after`).

Proof, directly from the internal axioms of `Cat.Consistent` (the `aarch64.cat` port; the bridge
may not import the `SinglePE` proofs, rwcheck C2), as reviewer-2 MED-P5 asks:
* `coRW` (`irreflexive poRW; rf`) excludes a po-later source: the read is `po`-before it at the
  same byte (`no_future_src`);
* `coWM` (`irreflexive poWM; ca`) excludes an overwritten source: a same-byte write `k` between
  the source and the read gives `co src k`, so `fr read k` and `po k read`, a `poWM; ca` cycle
  (`no_overwrite`).
So the chosen source is the po-latest earlier same-byte write, or the initial write if there is
none: `src` (`lastW`), and the observed value is its value.
-/

namespace IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false
open IsaWitness.Std.MemModel

variable {bs : List BAcc}

theorem lastW_eq_some (a : Addr) (j : Fin bs.length) (hw : bs[j].isWrite = true)
    (ha : bs[j].addr = a) : ∀ n, n ≤ bs.length → j.val < n →
    (∀ k : Fin bs.length, j < k → k.val < n →
      ¬ (bs[k].isWrite = true ∧ bs[k].addr = a)) →
    lastW bs a n = some j
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, hn, hj, hk => by
    have hn' : n < bs.length := hn
    simp only [lastW, hn', ↓reduceDIte]
    by_cases e : j.val = n
    · have : j = ⟨n, hn'⟩ := Fin.ext e
      subst this
      split
      · rfl
      · rename_i hne; exact absurd ⟨hw, ha⟩ hne
    · have hjn : j.val < n := by omega
      have := hk ⟨n, hn'⟩ (show j.val < n from hjn) (Nat.lt_succ_self n)
      split
      · rename_i hcond; exact absurd hcond this
      · exact lastW_eq_some a j hw ha n (Nat.le_of_succ_le hn) hjn
          (fun k h1 h2 => hk k h1 (Nat.lt_succ_of_lt h2))

theorem lastW_eq_none (a : Addr) : ∀ n, n ≤ bs.length →
    (∀ k : Fin bs.length, k.val < n → ¬ (bs[k].isWrite = true ∧ bs[k].addr = a)) →
    lastW bs a n = none
  | 0, _, _ => rfl
  | n + 1, hn, hk => by
    have hn' : n < bs.length := hn
    simp only [lastW, hn', ↓reduceDIte]
    split
    · rename_i hcond; exact absurd hcond (hk ⟨n, hn'⟩ (Nat.lt_succ_self n))
    · exact lastW_eq_none a n (Nat.le_of_succ_le hn) (fun k h => hk k (Nat.lt_succ_of_lt h))

variable {m0 : Addr → BitVec 8} {obs : Fin bs.length → BitVec 8}
  {srcf : Fin bs.length → BEv bs}

theorem exp_T (e : BEv bs) : (traceExec bs m0 obs srcf).Exp e := by
  cases e <;> simp [traceExec, evOfT, CandidateExec.Exp, CandidateExec.setOf]

theorem sameLoc_T (v : Variant) (a b : BEv bs) (h : locOf a = locOf b) :
    Cat.sameLoc v (traceExec bs m0 obs srcf) a b := by
  have hM : ∀ e, (traceExec bs m0 obs srcf).M e := by
    intro e; cases e <;>
      simp [traceExec, evOfT, CandidateExec.M, CandidateExec.setOf, Event.isM, Event.isR,
        Event.isW] <;> split <;> simp
  have hT : ∀ e, ¬ (traceExec bs m0 obs srcf).Tag e := by
    intro e; cases e <;> simp [traceExec, evOfT, CandidateExec.Tag, CandidateExec.setOf]
  have hN : ∀ e, sDiff (Cat.eValidPA (traceExec bs m0 obs srcf))
      (sInter (traceExec bs m0 obs srcf).Tag (traceExec bs m0 obs srcf).M) e :=
    fun e => ⟨Or.inl (Or.inl (hM e)), fun h => hT e h.1⟩
  exact Or.inl
    ⟨b, ⟨a, ⟨rfl, hN a⟩, (locRel_iffT m0 obs srcf v a b).2 h⟩, ⟨rfl, hN b⟩⟩

theorem po_T (i j : Fin bs.length) (h : i < j) : (traceExec bs m0 obs srcf).po (.inl i) (.inl j) :=
  ⟨i, j, rfl, rfl, h⟩

/-- `coRW`: a read does not read from a po-later write. -/
theorem no_future_src (v : Variant) (h : ValidSrc m0 obs srcf)
    (hc : Cat.Consistent v (traceExec bs m0 obs srcf)) (i j : Fin bs.length)
    (hr : bs[i].isWrite = false) (hs : srcf i = .inl j) : j < i := by
  have hw : bs[j].isWrite = true := by have := h.wr i hr; rw [hs] at this; exact this
  have ha : bs[j].addr = bs[i].addr := by have := h.loc i hr; rw [hs] at this; exact this
  rcases Nat.lt_or_ge j.val i.val with e | e
  · exact e
  · have hne : i.val ≠ j.val := fun q => by
      have : i = j := Fin.ext q
      subst this; rw [hr] at hw; exact Bool.false_ne_true hw
    have hij : i < j := by
      show i.val < j.val; omega
    exfalso
    apply hc.coRW (.inl i)
    refine ⟨.inl j, Or.inl (Or.inl ⟨.inl j,
      ⟨.inl i, ⟨rfl, exp_T _, (R_iffT m0 obs srcf _).2 hr⟩, po_T i j hij, sameLoc_T v _ _
        ha.symm⟩,
      ⟨rfl, exp_T _, (W_iffT m0 obs srcf _).2 hw⟩⟩), ?_⟩
    exact ⟨i, rfl, hr, hs.symm⟩

/-- `coWM`: a read does not read from a write that a po-earlier same-byte write overwrites. -/
theorem no_overwrite (v : Variant) (h : ValidSrc m0 obs srcf)
    (hc : Cat.Consistent v (traceExec bs m0 obs srcf)) (i k : Fin bs.length)
    (hr : bs[i].isWrite = false) (hki : k < i) (hkw : bs[k].isWrite = true)
    (hka : bs[k].addr = bs[i].addr) (hco : coB (srcf i) (.inl k)) : False := by
  apply hc.coWM (.inl k)
  refine ⟨.inl i, Or.inl (Or.inl ⟨.inl i,
    ⟨.inl k, ⟨rfl, exp_T _, (W_iffT m0 obs srcf _).2 hkw⟩, po_T k i hki, sameLoc_T v _ _
      hka⟩,
    ⟨rfl, exp_T _, (R_iffT m0 obs srcf _).2 hr⟩⟩), ?_⟩
  exact Or.inl ⟨srcf i, ⟨i, rfl, hr, rfl⟩, hco⟩

/-- In a consistent execution realizing a valid source choice, each read byte reads from its
replay source. -/
theorem srcf_eq_src (v : Variant) (h : ValidSrc m0 obs srcf)
    (hc : Cat.Consistent v (traceExec bs m0 obs srcf)) (i : Fin bs.length)
    (hr : bs[i].isWrite = false) : srcf i = src bs i := by
  have hwr := h.wr i hr
  have hloc := h.loc i hr
  unfold src
  cases hs : srcf i with
  | inl j =>
    rw [hs] at hwr hloc
    have hw : bs[j].isWrite = true := hwr
    have ha : bs[j].addr = bs[i].addr := hloc
    have hji := no_future_src v h hc i j hr hs
    rw [lastW_eq_some _ j hw ha i (Nat.le_of_lt i.isLt) hji ?_]
    rintro k hjk hki ⟨hkw, hka⟩
    exact no_overwrite v h hc i k hr hki hkw hka (by
      rw [hs]; exact ⟨hw, hkw, ha.trans hka.symm, hjk⟩)
  | inr a =>
    rw [hs] at hloc
    have hloc : a = bs[i].addr := hloc
    rw [lastW_eq_none _ i (Nat.le_of_lt i.isLt) ?_]
    · rw [hloc]
    · rintro k hki ⟨hkw, hka⟩
      exact no_overwrite v h hc i k hr hki hkw hka (by
        rw [hs]; exact ⟨rfl, hkw, hloc.trans hka.symm, trivial⟩)

/-- **B3c core**: in a consistent execution realizing a valid source choice, every observed read
byte is the replay value. -/
theorem obs_eq_replay (v : Variant) (h : ValidSrc m0 obs srcf)
    (hc : Cat.Consistent v (traceExec bs m0 obs srcf)) (i : Fin bs.length)
    (hr : bs[i].isWrite = false) : obs i = evVal m0 (.inl i) := by
  rw [← h.val i hr, srcf_eq_src v h hc i hr]
  simp only [evVal, hr, Bool.false_eq_true, ite_false]

end IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel

/-- **B3c**: a `Cat.Consistent` execution realizing a hardware run whose log is covered and in
range observes, at every read byte, the byte Sail's read gives there: the run's initial memory with
the earlier logged writes replayed (`bytesOfLog`'s value; `Thread.read_after`). -/
theorem obs_eq_replay (v : Variant) (x : HwTrace) (ex : CandidateExec (Thread.BEv x.bs))
    (hR : RealizesTrace x ex) (hc : Cat.Consistent v ex)
    (hcov : ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ e ∈ x.log, Thread.InRange e)
    (i : Fin x.bs.length) (hr : x.bs[i].isWrite = false) : x.obs i = x.bs[i].val := by
  obtain ⟨srcf, hv, rfl⟩ := hR
  rw [Thread.obs_eq_replay v hv hc i hr]
  exact Thread.toExec_val Thread.armCls x.log x.mem hcov hrange i

end IsaWitness.Std.MemModel.Bridge
