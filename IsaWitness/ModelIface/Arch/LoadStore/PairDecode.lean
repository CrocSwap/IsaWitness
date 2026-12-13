/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.LoadStore.PairDecode.Defs
import IsaWitness.ModelIface.Arch.LoadStore.PairDecode.Defs
public import IsaWitness.ModelIface.Arch.LoadStore.Pair

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: the pair decode choices

A pair load decode draws up to two CONSTRAINED UNPREDICTABLE choices before the end of decode: the
writeback
overlap `Unpredictable_WBOVERLAPLD` (site 1208; pre/post-index with `n = t` or `n = t2`, `n ≠ 31`),
then the
register overlap `Unpredictable_LDPOVERLAP` (site 1197; `t = t2`): NOP, UNDEF or UNKNOWN data. A
pair store has the
store overlap choice only (`wbDecodeST`, site 1209). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem ldpOverlap_reads (b overlap : Bool) {k : Bool → Prog} (hk : ∀ rtU, (k rtU).Reads ldstReads)
    :
    (ldpOverlap b overlap k).Reads ldstReads := by
  have e : ∀ {p : Prog}, p.Reads ldstReads → (EodCases.eodW b p).Reads ldstReads :=
    fun hp => EodCases.eodW_reads ldstReads_bti b hp
  unfold ldpOverlap
  split
  · refine .choose fun v => ?_
    split
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (hk _)
  · exact e (hk _)

theorem pairOverlapLD_reads (b ovWB ovLDP wb0 : Bool) {k : Bool → Bool → Bool → Prog}
    (hk : ∀ rtU wbU wb, (k rtU wbU wb).Reads ldstReads) : (pairOverlapLD b ovWB ovLDP wb0 k).Reads
        ldstReads := by
  have e : ∀ {p : Prog}, p.Reads ldstReads → (EodCases.eodW b p).Reads ldstReads :=
    fun hp => EodCases.eodW_reads ldstReads_bti b hp
  unfold pairOverlapLD
  split
  · refine .choose fun v => ?_
    split
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (.raise fun _ _ _ => rfl)
    · exact ldpOverlap_reads b ovLDP fun _ => hk _ _ _
    · exact ldpOverlap_reads b ovLDP fun _ => hk _ _ _
  · exact ldpOverlap_reads b ovLDP fun _ => hk _ _ _

/-! ## Effects -/

theorem peodW (b : Bool) {k : Prog} (hk : PFx k) : PFx (EodCases.eodW b k) := by
  unfold EodCases.eodW EodCases.bteCall
  split
  · exact ⟨.test (.call fun _ => hk.w) hk.w,
      .test (.call (fun _ => by simp [Call.kind, Exc.kind, gprPairCalls]) fun _ => hk.c) hk.c,
      .test (.call fun _ => hk.k) hk.k⟩
  · exact hk

theorem praise (e : State → exception) : PFx (.raise e) := ⟨.raise, .raise, .raise⟩

theorem ldpOverlap_fx (b overlap : Bool) {k : Bool → Prog} (hk : ∀ rtU, PFx (k rtU)) :
    PFx (ldpOverlap b overlap k) := by
  unfold ldpOverlap
  split
  · have h : ∀ v : Int, PFx (match Sail.Int.toNatChecked v with
        | 0 => EodCases.eodW b nopProg
        | 1 => EodCases.eodW b undefProg
        | _ => EodCases.eodW b (k true)) := by
      intro v
      split
      · exact peodW b (praise _)
      · exact peodW b (praise _)
      · exact peodW b (hk _)
    exact ⟨.choose fun _ => (h _).w, .choose fun _ => (h _).c, .choose (by simp [gprPairChoices])
        fun _ => (h _).k⟩
  · exact peodW b (hk _)

theorem pairOverlapLD_fx (b ovWB ovLDP wb0 : Bool) {k : Bool → Bool → Bool → Prog}
    (hk : ∀ rtU wbU wb, PFx (k rtU wbU wb)) : PFx (pairOverlapLD b ovWB ovLDP wb0 k) := by
  unfold pairOverlapLD
  split
  · have h : ∀ v : Int, PFx (match Sail.Int.toNatChecked v with
        | 0 => EodCases.eodW b nopProg
        | 1 => EodCases.eodW b undefProg
        | 2 => ldpOverlap b ovLDP fun rtU => k rtU true wb0
        | _ => ldpOverlap b ovLDP fun rtU => k rtU false false) := by
      intro v
      split
      · exact peodW b (praise _)
      · exact peodW b (praise _)
      · exact ldpOverlap_fx b ovLDP fun _ => hk _ _ _
      · exact ldpOverlap_fx b ovLDP fun _ => hk _ _ _
    exact ⟨.choose fun _ => (h _).w, .choose fun _ => (h _).c, .choose (by simp [gprPairChoices])
        fun _ => (h _).k⟩
  · exact ldpOverlap_fx b ovLDP fun _ => hk _ _ _

theorem pairOverlapST_fx (b overlap : Bool) {k : Bool → Prog} (hk : ∀ rtU, PFx (k rtU)) :
    PFx (wbOverlapST b overlap k) := by
  unfold wbOverlapST
  split
  · have h : ∀ v : Int, PFx (match Sail.Int.toNatChecked v with
        | 0 => EodCases.eodW b (k false)
        | 1 => EodCases.eodW b nopProg
        | 2 => EodCases.eodW b undefProg
        | _ => EodCases.eodW b (k true)) := by
      intro v
      split
      · exact peodW b (hk _)
      · exact peodW b (praise _)
      · exact peodW b (praise _)
      · exact peodW b (hk _)
    exact ⟨.choose fun _ => (h _).w, .choose fun _ => (h _).c, .choose (by simp [gprPairChoices])
        fun _ => (h _).k⟩
  · exact peodW b (hk _)

theorem ldp_pair (t : State) : ∃ v : Int,
    ConstrainUnpredictable .Unpredictable_LDPOVERLAP t = .ok (rankLDP (Sail.Int.toNatChecked v))
        (bumpState 1197 t) ∧
    ∀ g : Int → Prog, (Prog.choose 1197 (.range 0 2) g).run t = (g v).run (bumpState 1197 t) := by
  obtain ⟨v, hv⟩ : ∃ v, undefined_range_at (nextLabel 1197 t) 0 2 (bumpState 1197 t) = .ok v
      (bumpState 1197 t) :=
    ⟨_, rfl⟩
  refine ⟨v, ?_, fun g => ?_⟩
  · simp only [ConstrainUnpredictable, C47PickLDPOVERLAP, bind_assoc, bind_map_left]
    rw [bind_okS (occLabel_run 1197 t), bind_okS hv]
    rfl
  · simp only [Prog.run_choose, Undef.run]
    simp only [hv]

theorem ldpBlock_run (b ovLDP : Bool) (msg3 msg4 : String) (dsOk : Bool) (hds : dsOk = true)
    (m : Bool → SailM Unit) (k : Bool → Prog) (t : State) (hb : featureAt t.regs .FEAT_BTI = b)
    (nrw : t.regs.PSTATE.nRW = 0#1) (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ rtU (u : State), u.regs = t.regs → m rtU u = (k rtU).run u) :
    (ldpBlock ovLDP msg3 >>= fun rt => ArmFull.assert dsOk msg4 >>= fun _ =>
      __ArmCertEndOfDecode () >>= fun _ => m rt) t = (ldpOverlap b ovLDP k).run t := by
  subst hds
  unfold ldpBlock ldpOverlap
  cases ovLDP
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, ArmFull.assert, PreSail.assert]
    exact EodCases.eod_bind b _ _ t hb nrw aa64 (hmk _ t rfl)
  obtain ⟨v, hcu, hch⟩ := ldp_pair t
  simp only [↓reduceIte, bind_assoc, pure_bind]
  rw [bind_okS hcu, hch]
  have hr : (bumpState 1197 t).regs = t.regs := rfl
  rcases rank_cases (Sail.Int.toNatChecked v) with h | h | h | h
  · simp (config := { decide := true }) only [h, rankLDP, beq_self_eq_true, ↓reduceIte,
      ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact nop_run b (bumpState 1197 t) hb nrw aa64 _
  · simp (config := { decide := true }) only [h, rankLDP, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact EodCases.eod_bind b _ undefProg _ hb nrw aa64 rfl
  · simp (config := { decide := true }) only [h, rankLDP, ↓reduceIte, ArmFull.assert,
      PreSail.assert, pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact EodCases.eod_bind b _ _ _ hb nrw aa64 (hmk _ _ hr)
  · have h0 : (Sail.Int.toNatChecked v == 0) = false := by simp; omega
    have h1 : (Sail.Int.toNatChecked v == 1) = false := by simp; omega
    match hR : Sail.Int.toNatChecked v, h with
    | n + 3, _ =>
      simp (config := { decide := true }) only [hR, rankLDP, ↓reduceIte, ArmFull.assert,
          PreSail.assert, pure_bind,
        bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or, Bool.false_eq_true] at h0 h1 ⊢
      exact EodCases.eod_bind b _ _ _ hb nrw aa64 (hmk _ _ hr)

theorem pairDecodeLD_run (b ovWB ovLDP wb0 : Bool) (msg1 msg3 msg4 : String) (dsOk : Bool) (hds :
    dsOk = true)
    (m : Bool → Bool → Bool → SailM Unit) (k : Bool → Bool → Bool → Prog) (t : State)
    (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ rtU wbU wb (u : State), u.regs = t.regs → m rtU wbU wb u = (k rtU wbU wb).run u) :
    pairDecodeLD ovWB ovLDP wb0 msg1 msg3 msg4 dsOk m t = (pairOverlapLD b ovWB ovLDP wb0 k).run t
        := by
  unfold pairDecodeLD pairOverlapLD wbldBlock
  cases ovWB
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact ldpBlock_run b ovLDP msg3 msg4 dsOk hds _ _ t hb nrw aa64 fun rtU u hu => hmk _ _ _ u hu
  obtain ⟨v, hcu, hch⟩ := wbld_pair t
  simp only [↓reduceIte, bind_assoc]
  rw [bind_okS hcu, hch]
  have hr : (bumpState 1208 t).regs = t.regs := rfl
  rcases rank_cases (Sail.Int.toNatChecked v) with h | h | h | h
  · simp (config := { decide := true }) only [h, rankLD, beq_self_eq_true, ↓reduceIte,
      ArmFull.assert,
      PreSail.assert, pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact nop_run b (bumpState 1208 t) hb nrw aa64 _
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact EodCases.eod_bind b _ undefProg _ hb nrw aa64 rfl
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact ldpBlock_run b ovLDP msg3 msg4 dsOk hds _ _ _ hb nrw aa64 fun rtU u hu =>
        hmk _ _ _ u (hu.trans hr)
  · have h0 : (Sail.Int.toNatChecked v == 0) = false := by simp; omega
    have h1 : (Sail.Int.toNatChecked v == 1) = false := by simp; omega
    have h2 : (Sail.Int.toNatChecked v == 2) = false := by simp; omega
    match hR : Sail.Int.toNatChecked v, h with
    | n + 3, _ =>
      simp (config := { decide := true }) only [hR, rankLD, ↓reduceIte, ArmFull.assert,
          PreSail.assert, pure_bind,
        bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or, Bool.false_eq_true] at h0 h1 h2 ⊢
      exact ldpBlock_run b ovLDP msg3 msg4 dsOk hds _ _ _ hb nrw aa64 fun rtU u hu =>
          hmk _ _ _ u (hu.trans hr)

/-! ## Effects of a pair `EodCases` specification -/

namespace PairEffects

variable {F : Type}

end PairEffects

end
end IsaWitness.Std.LdstKit
