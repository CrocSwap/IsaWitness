/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.Cycle.Proof.CensusV2
public import IsaWitness.Forms.Api

/-!
# S3 V2 census footprint discharge (`census_enc_v2` + `drawsSafe_s3_free`, D879)

Ports the generic census footprint lemmas from v10 (`S3CensusFpCore.writeFpOKDedup_of_sub`,
`S3CensusFp.{censusU_ok, censusDedup, censusSets_of_writes, censusSets_of_ready}`) and combines
them with `Cycle.Proof.CensusV2` so `S3V2F.census_enc_v2` reduces to per-form data checks plus
`ReadySet` on the non-data (branch) forms, and `S3V2F.drawsSafe_s3_free` is unconditional.
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Proof.S3V2.CensusFp
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Cycle.Proof.Census IsaWitness.Cycle.Proof.CensusPT IsaWitness.Cycle.Proof.CensusV2
open IsaWitness.Forms.Api

public section

theorem pairwise_disj_of {ls : Footprint}
    (h : ls.Pairwise (fun a b => LocAlg.overlap a b = false ∧ LocAlg.overlap b a = false)) :
    ls.Pairwise Exception.Disj :=
  h.imp (fun {_ _} hab => hab)

theorem writeFpOKDedup_of_sub {W U : Footprint}
    (hU : ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
      (S3CensusFpCore.entryFp el).Pairwise Exception.Disj ∧
      (S3CensusFpCore.entryFp el).Nodup ∧
      ∀ b ∈ U, b ∉ S3CensusFpCore.entryFp el →
        ∀ a ∈ S3CensusFpCore.entryFp el, Exception.Disj a b)
    (hW : ∀ b ∈ W, b ∈ U) (hd : W.Pairwise Exception.Disj) (hn : W.Nodup) :
    S3CensusFpCore.WriteFpOKDedup W := by
  intro el hel
  obtain ⟨he, hen, hx⟩ := hU el hel
  have hmem : ∀ b ∈ S3CensusFpCore.dedupFp el W, b ∈ U ∧ b ∉ S3CensusFpCore.entryFp el := by
    intro b hb
    simp only [S3CensusFpCore.dedupFp, List.mem_filter, decide_eq_true_eq] at hb
    exact ⟨hW b hb.1, hb.2⟩
  refine ⟨List.pairwise_append.2 ⟨he, hd.filter _,
      fun a ha b hb => hx b (hmem b hb).1 (hmem b hb).2 a ha⟩,
    List.nodup_append.2 ⟨hen, hn.filter _, ?_⟩⟩
  intro a ha b hb hab
  subst hab
  exact (hmem a hb).2 ha

/-- The census universe: every census footprint lies in it (`censusWritesFp_sub`). -/
@[expose] def censusU : Footprint := censusLocs ++ CycleAmbient.tail ++ [.bInt .SEE]

private theorem censusU_bool : ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
    (S3CensusFpCore.entryFp el).Pairwise
      (fun a b => LocAlg.overlap a b = false ∧ LocAlg.overlap b a = false) ∧
    (S3CensusFpCore.entryFp el).Nodup ∧
    ∀ b ∈ censusU, b ∈ S3CensusFpCore.entryFp el ∨
      ∀ a ∈ S3CensusFpCore.entryFp el,
        (LocAlg.overlap a b = false ∧ LocAlg.overlap b a = false) := by
  intro el hel
  rcases hel with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The census universe against exception entry (checked once for EL1 and EL2). -/
theorem censusU_ok : ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
    (S3CensusFpCore.entryFp el).Pairwise Exception.Disj ∧
    (S3CensusFpCore.entryFp el).Nodup ∧
    ∀ b ∈ censusU, b ∉ S3CensusFpCore.entryFp el →
      ∀ a ∈ S3CensusFpCore.entryFp el, Exception.Disj a b := by
  intro el hel
  obtain ⟨h1, h2, h3⟩ := censusU_bool el hel
  exact ⟨pairwise_disj_of h1, h2, fun b hb hn a ha => ((h3 b hb).resolve_left hn) a ha⟩

theorem censusWritesFp_sub {f : Form} {w : FormWitness f}
    (h2 : ∀ l ∈ callWrites w.effects.calls, l ∈ censusCallLocs) :
    ∀ b ∈ censusWritesFp w, b ∈ censusU := by
  intro b hb
  simp only [censusWritesFp, censusWritesNC, List.mem_insert_iff, List.mem_append,
    censusWrites, List.mem_filter, decide_eq_true_eq] at hb
  have hc : b ∈ censusLocs ++ CycleAmbient.tail → b ∈ censusU :=
    fun h => List.mem_append_left _ h
  rcases hb with rfl | ⟨⟨_, h⟩, _⟩ | h
  · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  · exact hc (List.mem_append_left _ h)
  · rcases List.mem_append.1 (show b ∈ s3DataLocs ++ CycleAmbient.tail from h2 b h) with hd | ha
    · exact hc (List.mem_append_left _
        (show b ∈ s3DataLocs ++ branchLocs from List.mem_append_left _ hd))
    · exact hc (List.mem_append_right _ ha)

/-- `WriteFpOKDedup (censusWritesFp w)` from the call-loc, disjointness and nodup checks. -/
theorem censusDedup {f : Form} {w : FormWitness f}
    (h2 : ∀ l ∈ callWrites w.effects.calls, l ∈ censusCallLocs)
    (hd : (censusWritesFp w).Pairwise Exception.Disj)
    (hn : (censusWritesFp w).Nodup) :
    S3CensusFpCore.WriteFpOKDedup (censusWritesFp w) :=
  writeFpOKDedup_of_sub censusU_ok (censusWritesFp_sub h2) hd hn

theorem progSetsSat_of_writes {ws : Footprint} {p : Prog} (h : p.Writes ws) :
    ProgSetsSat (fun _ fp => ∀ l ∈ fp, l ∈ ws) p := by
  induction h with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs hfp ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

theorem ProgSetsSat.and {P Q : (State → Regs → Regs) → Footprint → Prop} {p : Prog}
    (hP : ProgSetsSat P p) (hQ : ProgSetsSat Q p) :
    ProgSetsSat (fun g fp => P g fp ∧ Q g fp) p := by
  induction hP with
  | done => exact .done
  | setRegs hp _ ih => cases hQ with | setRegs hq hqk => exact .setRegs ⟨hp, hq⟩ (ih hqk)
  | bump _ ih => cases hQ with | bump hqk => exact .bump (ih hqk)
  | skip _ ih => cases hQ with | skip hqk => exact .skip (ih hqk)
  | peek _ ih => cases hQ with | peek hqk => exact .peek (fun v => ih v (hqk v))
  | choose _ ih => cases hQ with | choose hqk => exact .choose (fun v => ih v (hqk v))
  | test _ _ iht ihe =>
    cases hQ with | test hqt hqe => exact .test (iht hqt) (ihe hqe)
  | call _ ih => cases hQ with | call hqk => exact .call (fun v => ih v (hqk v))
  | raise => exact .raise

theorem ProgSetsSat.imp' {P P' : (State → Regs → Regs) → Footprint → Prop} {p : Prog}
    (hPP : ∀ g fp, P g fp → P' g fp) (h : ProgSetsSat P p) : ProgSetsSat P' p := by
  induction h with
  | done => exact .done
  | setRegs hp _ ih => exact .setRegs (hPP _ _ hp) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

/-- Data-only programs: `Prog.Writes` into the census footprint gives census register updates. -/
theorem censusSets_of_writes {W ws : Footprint} {p : Prog} (h : p.Writes ws)
    (hwW : ∀ l ∈ ws, l ∈ W) (hws : ∀ l ∈ ws, l ∈ s3DataLocs) :
    ProgSetsSat (CensusSet W) p := by
  induction h with
  | done => exact .done
  | setRegs hfp _ ih =>
    exact .setRegs ⟨fun l hl => hwW l (hfp l hl), .inl fun l hl => hws l (hfp l hl)⟩ ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

/-- Branch programs: `ReadySet` + disjointness from frame/KMC/translation-control/IT. -/
theorem censusSets_of_ready {W ws : Footprint} {p : Prog} (hR : ProgSetsSat ReadySet p)
    (h : p.Writes ws) (hwW : ∀ l ∈ ws, l ∈ W)
    (hEF : ∀ k ∈ execFrameLocs, ∀ l ∈ ws, LocAlg.overlap k l = false)
    (hK : ∀ k ∈ kmcLocs, ∀ l ∈ ws, LocAlg.overlap k l = false)
    (hT : ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ ws, LocAlg.overlap k l = false)
    (hI : ∀ l ∈ ws, LocAlg.overlap (.field .ShouldAdvanceIT) l = false) :
    ProgSetsSat (CensusSet W) p :=
  ProgSetsSat.imp'
    (fun _ _ ⟨hfp, hr⟩ => ⟨fun l hl => hwW l (hfp l hl), .inr ⟨hr,
      fun k hk l hl => hEF k hk l (hfp l hl),
      fun k hk l hl => hK k hk l (hfp l hl),
      fun k hk l hl => hT k hk l (hfp l hl),
      fun l hl => hI l (hfp l hl)⟩⟩)
    (ProgSetsSat.and (progSetsSat_of_writes h) hR)

/-- Every declared write in `censusLocs` is already in `censusWritesFp w`. -/
theorem mem_censusWritesFp_of_mem {f : Form} {w : FormWitness f} {l : Loc}
    (hw : l ∈ w.effects.writes) (hc : l ∈ censusLocs) : l ∈ censusWritesFp w := by
  unfold censusWritesFp censusWritesNC censusWrites
  simp only [List.mem_insert_iff, List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases hcall : l ∈ callWrites w.effects.calls
  · exact .inr (.inr hcall)
  · exact .inr (.inl ⟨⟨hw, hc⟩, hcall⟩)

/-- **Unconditional `S3V2F.drawsSafe_s3_free`** for `Census.fullInventory I` of any Forms
instance `I`. -/
theorem drawsSafe_s3_free_of_instance {Q : ∀ {α : Type}, State → Call α → Prop}
    {V : Prog → Prop} (I : Instance Q V) :
    S3PartTakenCensusV2.S3V2F.drawsSafe_s3_free (Census.fullInventory I) :=
  fun inv s c acc H => CensusV2.drawsSafe_of_hyp I inv s c acc H.toS3HypG

/-- **`S3V2F.census_enc_v2`** for `Census.fullInventory I` of any Forms instance `I` at
`@CensusEncQV2` and `ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm`, discharging
`WriteFpOKDedup` via `censusDedup` and data-only `ProgSetsSat` via `censusSets_of_writes`. -/
theorem census_enc_v2_of_instance
    (I : Instance @CensusEncQV2
      (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm))
    (hk : ∀ (f : Form) (d : FormData f), I.data f = some d →
      ∀ k ∈ d.raiseKinds, k ∈ partTakenKinds)
    (hLs : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w →
      ∀ k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind),
        k ∈ w.effects.calls → f ∈ ls64Forms)
    (hCallLocs : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w →
      ∀ l ∈ callWrites w.effects.calls, l ∈ censusCallLocs)
    (hDisj : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w →
      (censusWritesFp w).Pairwise Exception.Disj)
    (hNodup : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w →
      (censusWritesFp w).Nodup)
    (hSets : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w →
      (∀ l ∈ w.effects.writes, l ∈ s3DataLocs) ∨
      ((∀ l ∈ w.effects.writes, l ∈ censusLocs) ∧
       (∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields),
         cs ∈ w.spec.cases → ∀ fields, ProgSetsSat ReadySet (cs.prog real fields)) ∧
       (∀ k ∈ execFrameLocs, ∀ l ∈ w.effects.writes, LocAlg.overlap k l = false) ∧
       (∀ k ∈ kmcLocs, ∀ l ∈ w.effects.writes, LocAlg.overlap k l = false) ∧
       (∀ k ∈ ArchFacts.translationControlLocs,
         ∀ l ∈ w.effects.writes, LocAlg.overlap k l = false) ∧
       (∀ l ∈ w.effects.writes, LocAlg.overlap (.field .ShouldAdvanceIT) l = false))) :
    S3PartTakenCensusV2.S3V2F.census_enc_v2 (Census.fullInventory I) := by
  have hFp : ∀ (f : Form) (w : FormWitness f), Census.fullInventory I f = some w →
      CensusFpOK w := by
    intro f w hw
    have h2 := hCallLocs f w hw
    have hd := hDisj f w hw
    have hn := hNodup f w hw
    refine ⟨?_, h2, censusDedup h2 hd hn, hd, hn⟩
    rcases hSets f w hw with hdata | ⟨hcl, hR, hEF, hK, hT, hI⟩
    · intro real _ _ cs hcs fields
      exact censusSets_of_writes (w.effects.writes_ok cs hcs real fields)
        (fun l hl => mem_censusWritesFp_of_mem hl (List.mem_append_left _ (hdata l hl))) hdata
    · intro real _ _ cs hcs fields
      exact censusSets_of_ready (hR real cs hcs fields) (w.effects.writes_ok cs hcs real fields)
        (fun l hl => mem_censusWritesFp_of_mem hl (hcl l hl)) hEF hK hT hI
  have hC := partTakenCensus2_encV2 I (fun _ _ h => h) (fun _ h => h) hk hFp hLs
  exact fun inv s c acc H => CensusV2.census2_of_hyp I hC inv s c acc H.toS3HypG

end

end IsaWitness.Cycle.Proof.S3V2.CensusFp
