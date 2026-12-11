/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.WriteReceipt
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryFps
import all IsaWitness.Std.Arch.Exception.Internal.SveRestore
import IsaWitness.Std.Model.Agree
import IsaWitness.Std.Model.SimdAccess

/-!
# S3 census footprint core: entry-overlap-tolerant write footprints

The census footprint `W` of a form (its program writes, the call writes and `SEE`) may share locations with the
exception-entry footprint: SIMD programs write the Z registers, which `MaybeZeroSVEUppers` also writes (`sveFp`),
and branch programs write the PC and the branch bookkeeping that entry also sets. Entry already restores those
locations, so the receipt-composition argument only needs the **deduplicated** combined footprint
`entryFp el ++ dedupFp el W` to be pairwise disjoint and duplicate-free (`WriteFpOKDedup`). On a `W` disjoint from
entry this is the old `WriteFpOK` condition.

* `restore_compose_dedup`: the receipt composition with duplicates allowed.
* `receipt_transport_dedup` / `exceptionOutcomeTaken_of_entry_dedup`: `Iesb.receiptMem_transport` /
  `Iesb.exceptionOutcomeTaken_of_entry` under `WriteFpOKDedup`-style premises.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof.S3CensusFpCore
set_option autoImplicit false

public section

/-- The register footprint of an entry at `el`, sub-effects included. -/
@[expose] def entryFp (el : BitVec 2) : Footprint :=
  entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)

/-- The part of a census footprint that entry does not already restore. -/
@[expose] def dedupFp (el : BitVec 2) (W : Footprint) : Footprint :=
  W.filter (fun l => decide (l ∉ entryFp el))

/-- **Census footprint condition, entry overlap allowed.** -/
@[expose] def WriteFpOKDedup (W : Footprint) : Prop :=
  ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
    (entryFp el ++ dedupFp el W).Pairwise Disj ∧ (entryFp el ++ dedupFp el W).Nodup

theorem entryFootprint_split (el : BitVec 2) (Y : Footprint) :
    entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ Y)) = entryFp el ++ Y := by
  unfold entryFp entryFootprint
  simp only [List.append_assoc]

theorem dedupFp_eq_self {el : BitVec 2} {W : Footprint} (hn : (entryFp el ++ W).Nodup) : dedupFp el W = W := by
  unfold dedupFp
  refine List.filter_eq_self.2 fun l hl => ?_
  simp only [decide_eq_true_eq]
  intro hE
  rw [List.nodup_append] at hn
  first
  | exact hn.2.2 hE hl
  | exact hn.2.2 _ hE _ hl rfl
  | exact absurd rfl (hn.2.2 _ hE _ hl)

/-- **The old footprint condition implies the new one.** If `W` is disjoint from entry (`entryFootprint el (… ++ W)`
pairwise disjoint and duplicate-free, today's `WriteFpOK`), then `WriteFpOKDedup W`, and `W` itself is pairwise
disjoint and duplicate-free. -/
theorem writeFpOK_of_entryDisjoint {W : Footprint}
    (h : ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
      (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ W))).Pairwise Disj ∧
      (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ W))).Nodup) :
    WriteFpOKDedup W ∧ W.Pairwise Disj ∧ W.Nodup := by
  obtain ⟨hd1, hn1⟩ := h 1#2 (.inl rfl)
  rw [entryFootprint_split] at hd1 hn1
  refine ⟨fun el hel => ?_, hd1.sublist (List.sublist_append_right _ _), hn1.sublist (List.sublist_append_right _ _)⟩
  obtain ⟨hd, hn⟩ := h el hel
  rw [entryFootprint_split] at hd hn
  rw [dedupFp_eq_self hn]
  exact ⟨hd, hn⟩

/-- **Receipt composition, duplicates allowed.** -/
theorem restore_compose_dedup (X : Footprint) (el : BitVec 2) (hX : X.Pairwise Disj) (hXn : X.Nodup)
    (hdisj : (entryFp el ++ dedupFp el X).Pairwise Disj) (hnodup : (entryFp el ++ dedupFp el X).Nodup)
    (s e t : Regs) (h1 : X.restore s e = s) (h2 : (entryFp el).restore e t = e) :
    (entryFp el ++ X).restore s t = s := by
  have hsub : X ⊆ entryFp el ++ dedupFp el X := by
    intro l hl
    by_cases h : l ∈ entryFp el
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨hl, by simpa using h⟩)
  have hse := restore_mono X hXn _ hsub hdisj s e h1
  have het := restore_mono _ (hnodup.sublist (List.sublist_append_left _ _)) _
    (List.subset_append_left _ _) hdisj e t h2
  have hL := restore_trans hdisj s e t hse het
  rw [restore_append] at hL ⊢
  have hp : X.Perm (dedupFp el X ++ X.filter (fun l => !decide (l ∉ entryFp el))) :=
    (List.filter_append_perm _ X).symm
  rw [restore_perm hp hX, restore_append, hL, restore_self]

private theorem procState_ext' (p q : ProcState) (hn : p.N = q.N ∧ p.Z = q.Z ∧ p.C = q.C ∧ p.V = q.V)
    (h : ∀ f : PField, f.get p = f.get q) : p = q := by
  have kD := h .D; have kA := h .A; have kI := h .I; have kF := h .F; have kEX := h .EXLOCK
  have kPAN := h .PAN; have kUAO := h .UAO; have kDIT := h .DIT; have kTCO := h .TCO; have kPM := h .PM
  have kPP := h .PPEND; have kBT := h .BTYPE; have kZA := h .ZA; have kSM := h .SM; have kAI := h .ALLINT
  have kSS := h .SS; have kIL := h .IL; have kEL := h .EL; have kRW := h .nRW; have kSP := h .SP
  have kQ := h .Q; have kGE := h .GE; have kSSBS := h .SSBS; have kIT := h .IT; have kJ := h .J
  have kT := h .T; have kE := h .E; have kM := h .M
  obtain ⟨hN, hZ, hC, hV⟩ := hn
  cases p; cases q
  simp only [PField.get] at *
  subst_vars
  rfl

/-- Agreement on the entry reads fixes `PSTATE`. -/
theorem pstate_of_agree {a b : Regs} (h : Agree entryReadLocs a b) : a.PSTATE = b.PSTATE := by
  have hn := congrArg (fun r : Regs => r.PSTATE) (h .nzcv (by rw [entryReadLocs_eq]; decide))
  simp only [Loc.copy] at hn
  exact procState_ext' _ _
    ⟨by have h' := congrArg ProcState.N hn; exact h', by have h' := congrArg ProcState.Z hn; exact h',
     by have h' := congrArg ProcState.C hn; exact h', by have h' := congrArg ProcState.V hn; exact h'⟩
    (fun f => SimdAccess.agree_pstateField h f (by rw [entryReadLocs_eq]; cases f <;> decide))

/-- **Receipt transport, entry overlap allowed** (`TakenMem` memory). -/
theorem receipt_transport_dedup (X : Footprint) (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (hel : el ≠ 0#2) (s e t : State) (hX : X.Pairwise Disj) (hXn : X.Nodup)
    (hdisj : (entryFp el ++ dedupFp el X).Pairwise Disj) (hnodup : (entryFp el ++ dedupFp el X).Nodup)
    (ha64 : s.regs.PSTATE.nRW = 0#1) (hview : Agree entryReadLocs s.regs e.regs)
    (hregs : X.restore s.regs e.regs = s.regs) (hmem : TakenMem s e)
    (h : Receipt entrySub el rec ret off e t) :
    ReceiptMem TakenMem { entrySub with spe := entrySub.spe ++ X } el rec ret off s t := by
  obtain ⟨q, d, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hP : e.regs.PSTATE = s.regs.PSTATE := (pstate_of_agree hview).symm
  unfold ReceiptMem
  refine ⟨q, d, reads_transport_agree q el rec off hel s e ha64 hview hR, h1, h2, ?_, h4, h5, ?_,
    takenMem_congr h7 h8 hmem⟩
  · rw [h3, hP]
  · show (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ X))).restore s.regs t.regs = s.regs
    rw [entryFootprint_split]
    exact restore_compose_dedup X el hX hXn hdisj hnodup s.regs e.regs t.regs hregs h6

/-- **The relaxed S3 outcome from an observed entry, entry overlap allowed.** -/
theorem exceptionOutcomeTaken_of_entry_dedup (X : Footprint) (cls : Cycle.ExceptionClass)
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s e t : State) (hcls : cls = Cycle.ExceptionClass.ofException rec.exceptype)
    (hEL : t.regs.PSTATE.EL = el)
    (hfar : reportsFar rec.exceptype = true → t.regs.bank_BitVec_64 (Cycle.farOf el) = rec.vaddress)
    (hX : X.Pairwise Disj) (hXn : X.Nodup)
    (hdisj : (entryFp el ++ dedupFp el X).Pairwise Disj) (hnodup : (entryFp el ++ dedupFp el X).Nodup)
    (ha64 : s.regs.PSTATE.nRW = 0#1) (hview : Agree entryReadLocs s.regs e.regs)
    (hregs : X.restore s.regs e.regs = s.regs) (hmem : TakenMem s e)
    (h : Receipt entrySub el rec ret off e t) :
    ExceptionOutcomeTaken X cls s t := by
  have hne : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  exact ⟨el, rec, ret, off, hel.elim .inl (fun h => .inr (.inl h)), hcls, hEL,
    receipt_transport_dedup X el rec ret off hne s e t hX hXn hdisj hnodup ha64 hview hregs hmem h, hfar⟩

/-! ## Non-vacuity and negative control -/

/-- `Disj` is not `Decidable`; check its unfolded Bool form instead. -/
theorem pairwise_disj_of {L : Footprint}
    (h : L.Pairwise (fun a b => UserView.LocAlg.overlap a b = false ∧ UserView.LocAlg.overlap b a = false)) : L.Pairwise Disj := h.imp id

/-- A census footprint with a Z register satisfies the deduplicated condition... -/
theorem writeFpOKDedup_z0 : WriteFpOKDedup [.z 0, .bInt .SEE] := by
  intro el hel
  rcases hel with rfl | rfl <;> exact ⟨pairwise_disj_of (by decide +kernel), by decide +kernel⟩

/-- ...but not the plain one: `.z 0` is duplicated against `sveFp` (negative control). -/
theorem not_nodup_z0 : ¬ (entryFootprint 1#2 (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ [.z 0, .bInt .SEE]))).Nodup := by
  decide +kernel

/-- The composition lemma is not vacuous: its premises hold for `X = [.z 0]` on any equal states. -/
theorem restore_compose_dedup_sat (r : Regs) :
    (entryFp 1#2 ++ [Loc.z 0]).restore r r = r :=
  restore_compose_dedup [.z 0] 1#2 (pairwise_disj_of (by decide)) (by decide)
    (pairwise_disj_of (by decide +kernel)) (by decide +kernel) r r r
    (restore_self _ r) (restore_self _ r)


/-- **Subset form of `WriteFpOKDedup`**: a pairwise disjoint, duplicate-free footprint drawn from a universe `U`
is entry-compatible once `U` has been checked against entry (each `U` location either is an entry location or is
disjoint from all of them). The check of `U` is done once; per footprint only `W ⊆ U` remains. -/
theorem writeFpOKDedup_of_sub {W U : Footprint}
    (hU : ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 → (entryFp el).Pairwise Disj ∧ (entryFp el).Nodup ∧
      ∀ b ∈ U, b ∉ entryFp el → ∀ a ∈ entryFp el, Disj a b)
    (hW : ∀ b ∈ W, b ∈ U) (hd : W.Pairwise Disj) (hn : W.Nodup) : WriteFpOKDedup W := by
  intro el hel
  obtain ⟨he, hen, hx⟩ := hU el hel
  have hmem : ∀ b ∈ dedupFp el W, b ∈ U ∧ b ∉ entryFp el := by
    intro b hb
    simp only [dedupFp, List.mem_filter, decide_eq_true_eq] at hb
    exact ⟨hW b hb.1, hb.2⟩
  refine ⟨List.pairwise_append.2 ⟨he, hd.filter _, fun a ha b hb => hx b (hmem b hb).1 (hmem b hb).2 a ha⟩,
    List.nodup_append.2 ⟨hen, hn.filter _, ?_⟩⟩
  first
  | (intro a ha b hb hab; subst hab; exact (hmem a hb).2 ha)
  | (intro a ha hb; exact (hmem a hb).2 ha)

/-- The subset form is not vacuous: `[.z 0, .bInt .SEE]` inside the universe `[.z 0, .bInt .SEE]`. -/
theorem writeFpOKDedup_of_sub_sat : WriteFpOKDedup [.z 0, .bInt .SEE] := by
  have key : ∀ e : BitVec 2, e = 1#2 ∨ e = 2#2 → ∀ b ∈ ([.z 0, .bInt .SEE] : Footprint), b ∈ entryFp e ∨
      ∀ a ∈ entryFp e, (UserView.LocAlg.overlap a b = false ∧ UserView.LocAlg.overlap b a = false) := by
    intro e he
    rcases he with rfl | rfl <;> decide +kernel
  refine writeFpOKDedup_of_sub (U := [.z 0, .bInt .SEE]) (fun el hel => ?_) (fun _ hb => hb)
    (pairwise_disj_of (by decide +kernel)) (by decide +kernel)
  refine ⟨?_, ?_, fun b hb hn a ha => ((key el hel b hb).resolve_left hn) a ha⟩ <;>
    rcases hel with rfl | rfl
  · exact pairwise_disj_of (by decide +kernel)
  · exact pairwise_disj_of (by decide +kernel)
  · decide +kernel
  · decide +kernel

#print axioms writeFpOKDedup_of_sub
#print axioms writeFpOKDedup_of_sub_sat
end

#print axioms restore_compose_dedup
#print axioms exceptionOutcomeTaken_of_entry_dedup
#print axioms writeFpOKDedup_z0
#print axioms not_nodup_z0
#print axioms writeFpOK_of_entryDisjoint

end IsaWitness.Std.Cycle.Proof.S3CensusFpCore
