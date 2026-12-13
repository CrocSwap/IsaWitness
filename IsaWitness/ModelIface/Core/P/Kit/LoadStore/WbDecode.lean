/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.WbDecode.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.P.Kit.EodCases

@[expose] public section

/-! # LOAD/STORE kit: the writeback-overlap decode choices

A pre-index or post-index decode with `n = t` and `n ≠ 31` draws a CONSTRAINED UNPREDICTABLE choice
before the end of
decode: `Unpredictable_WBOVERLAPLD` (site 1208) for loads, `Unpredictable_WBOVERLAPST` (site 1209)
for stores. The
programs here give that choice in `EodCases` form (`eodW bti` at each end-of-decode point): NOP (the
end of decode,
then `EndOfInstruction`), UNDEF, UNKNOWN (load: the new base; store: the data) or the architected
alternative
(load: no writeback; store: the register data). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem wbOverlapLD_reads (b overlap : Bool) {k : Bool → Bool → Prog} (hk : ∀ wb wbU, (k wb
    wbU).Reads ldstReads) :
    (wbOverlapLD b overlap k).Reads ldstReads := by
  have e : ∀ {p : Prog}, p.Reads ldstReads → (EodCases.eodW b p).Reads ldstReads :=
    fun hp => EodCases.eodW_reads ldstReads_bti b hp
  unfold wbOverlapLD
  split
  · refine .choose fun v => ?_
    split
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (hk _ _)
    · exact e (hk _ _)
  · exact e (hk _ _)

theorem wbOverlapST_reads (b overlap : Bool) {k : Bool → Prog} (hk : ∀ rtU, (k rtU).Reads ldstReads)
    :
    (wbOverlapST b overlap k).Reads ldstReads := by
  have e : ∀ {p : Prog}, p.Reads ldstReads → (EodCases.eodW b p).Reads ldstReads :=
    fun hp => EodCases.eodW_reads ldstReads_bti b hp
  unfold wbOverlapST
  split
  · refine .choose fun v => ?_
    split
    · exact e (hk _)
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (.raise fun _ _ _ => rfl)
    · exact e (hk _)
  · exact e (hk _)

theorem memReady_regs {s t : State} (h : t.regs = s.regs) (hm : MemReady s) : MemReady t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]
  · exact hm.el0
  · exact hm.nRW
  · exact hm.noAArch32Above
  · exact hm.aa64el0
  · exact hm.securityEncoding
  · exact hm.implementationParameters

/-- The model's load overlap choice and the program's draw see the same value. -/
theorem wbld_pair (t : State) : ∃ v : Int,
    ConstrainUnpredictable .Unpredictable_WBOVERLAPLD t = .ok (rankLD (Sail.Int.toNatChecked v))
        (bumpState 1208 t) ∧
    ∀ g : Int → Prog, (Prog.choose 1208 (.range 0 3) g).run t = (g v).run (bumpState 1208 t) := by
  obtain ⟨v, hv⟩ : ∃ v, undefined_range_at (nextLabel 1208 t) 0 3 (bumpState 1208 t) = .ok v
      (bumpState 1208 t) :=
    ⟨_, rfl⟩
  refine ⟨v, ?_, fun g => ?_⟩
  · simp only [ConstrainUnpredictable, C47PickWBOVERLAPLD, bind_assoc, bind_map_left]
    rw [bind_okS (occLabel_run 1208 t), bind_okS hv]
    rfl
  · simp only [Prog.run_choose, Undef.run]
    simp only [hv]

/-- The model's store overlap choice and the program's draw see the same value. -/
theorem wbst_pair (t : State) : ∃ v : Int,
    ConstrainUnpredictable .Unpredictable_WBOVERLAPST t = .ok (rankST (Sail.Int.toNatChecked v))
        (bumpState 1209 t) ∧
    ∀ g : Int → Prog, (Prog.choose 1209 (.range 0 3) g).run t = (g v).run (bumpState 1209 t) := by
  obtain ⟨v, hv⟩ : ∃ v, undefined_range_at (nextLabel 1209 t) 0 3 (bumpState 1209 t) = .ok v
      (bumpState 1209 t) :=
    ⟨_, rfl⟩
  refine ⟨v, ?_, fun g => ?_⟩
  · simp only [ConstrainUnpredictable, C47PickWBOVERLAPST, bind_assoc, bind_map_left]
    rw [bind_okS (occLabel_run 1209 t), bind_okS hv]
    rfl
  · simp only [Prog.run_choose, Undef.run]
    simp only [hv]

theorem nop_run (b : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = b) (nrw :
    s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (k : Unit → SailM Unit) :
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction () >>= k) s = (EodCases.eodW b
        nopProg).run s :=
  EodCases.eod_bind b _ nopProg s hb nrw aa64 rfl

theorem undef_run (b : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = b) (nrw :
    s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) {α : Type} :
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        (sailThrow (.Error_Undefined ()) : SailM α) >>= fun _ => pure ())
      s = (EodCases.eodW b undefProg).run s :=
  EodCases.eod_bind b _ undefProg s hb nrw aa64 rfl


/-! ## The decode's overlap block, as the model writes it -/

theorem natCast_beq (a b : Nat) : ((a : Int) == (b : Int)) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  omega

theorem rank_cases (r : Nat) : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega

theorem wbDecodeLD_run (c0 : Constraint) (b overlap : Bool) (msg : String) (m : Bool → Bool → SailM
    Unit) (k : Bool → Bool → Prog)
    (t : State) (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ wb wbU (u : State), u.regs = t.regs → m wb wbU u = (k wb wbU).run u) :
    wbDecodeLD c0 overlap msg m t = (wbOverlapLD b overlap k).run t := by
  unfold wbDecodeLD wbOverlapLD
  cases overlap
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact EodCases.eod_bind b _ _ t hb nrw aa64 (hmk _ _ t rfl)
  obtain ⟨v, hcu, hch⟩ := wbld_pair t
  simp only [↓reduceIte, bind_assoc]
  rw [bind_okS hcu, hch]
  have hr : (bumpState 1208 t).regs = t.regs := rfl
  rcases rank_cases (Sail.Int.toNatChecked v) with h | h | h | h
  · simp (config := { decide := true }) only [h, rankLD, beq_self_eq_true, ↓reduceIte,
      ArmFull.assert, PreSail.assert,
      pure_bind, bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact nop_run b (bumpState 1208 t) hb nrw aa64 _
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact EodCases.eod_bind b _ undefProg _ hb nrw aa64 rfl
  · simp (config := { decide := true }) only [h, rankLD, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact EodCases.eod_bind b _ _ _ hb nrw aa64 (hmk _ _ _ hr)
  · have h0 : (Sail.Int.toNatChecked v == 0) = false := by simp; omega
    have h1 : (Sail.Int.toNatChecked v == 1) = false := by simp; omega
    have h2 : (Sail.Int.toNatChecked v == 2) = false := by simp; omega
    match hR : Sail.Int.toNatChecked v, h with
    | n + 3, _ =>
      simp (config := { decide := true }) only [hR, rankLD, ↓reduceIte, ArmFull.assert,
          PreSail.assert, pure_bind,
        bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or, Bool.false_eq_true] at h0 h1 h2 ⊢
      exact EodCases.eod_bind b _ _ _ hb nrw aa64 (hmk _ _ _ hr)

theorem wbDecodeST_run (b overlap : Bool) (msg : String) (m : Bool → SailM Unit) (k : Bool → Prog)
    (t : State) (hb : featureAt t.regs .FEAT_BTI = b) (nrw : t.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ rtU (u : State), u.regs = t.regs → m rtU u = (k rtU).run u) :
    wbDecodeST overlap msg m t = (wbOverlapST b overlap k).run t := by
  unfold wbDecodeST wbOverlapST
  cases overlap
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact EodCases.eod_bind b _ _ t hb nrw aa64 (hmk _ t rfl)
  obtain ⟨v, hcu, hch⟩ := wbst_pair t
  simp only [↓reduceIte, bind_assoc]
  rw [bind_okS hcu, hch]
  have hr : (bumpState 1209 t).regs = t.regs := rfl
  rcases rank_cases (Sail.Int.toNatChecked v) with h | h | h | h
  · simp only [h, rankST, beq_self_eq_true, ↓reduceIte, ArmFull.assert, PreSail.assert, pure_bind,
      bind_assoc,
      reduceCtorEq, Bool.or_true, Bool.true_or]
    exact EodCases.eod_bind b _ _ _ hb nrw aa64 (hmk _ _ hr)
  · simp (config := { decide := true }) only [h, rankST, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact nop_run b (bumpState 1209 t) hb nrw aa64 _
  · simp (config := { decide := true }) only [h, rankST, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_bind,
      bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or]
    exact EodCases.eod_bind b _ undefProg _ hb nrw aa64 rfl
  · have h0 : (Sail.Int.toNatChecked v == 0) = false := by simp; omega
    have h1 : (Sail.Int.toNatChecked v == 1) = false := by simp; omega
    have h2 : (Sail.Int.toNatChecked v == 2) = false := by simp; omega
    match hR : Sail.Int.toNatChecked v, h with
    | n + 3, _ =>
      simp (config := { decide := true }) only [hR, rankST, ↓reduceIte, ArmFull.assert,
          PreSail.assert, pure_bind,
        bind_assoc, reduceCtorEq, Bool.or_true, Bool.true_or, Bool.false_eq_true] at h0 h1 h2 ⊢
      exact EodCases.eod_bind b _ _ _ hb nrw aa64 (hmk _ _ hr)

end
end IsaWitness.Std.LdstKit
