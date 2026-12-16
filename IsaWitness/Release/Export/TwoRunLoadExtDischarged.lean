/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunLoadDischarged
public import IsaWitness.Release.Export.TwoRunLdpDischarged
import IsaWitness.Forms.Export.TwoRun

/-!
# [X] `Release.Export.TwoRunLoadExtDischarged`: discharged two-run rules for remaining GPR loads

Full Grades single-step contracts (`TwoRunStepFullP`, `_ns` variant using `Forms.TwoRun.sysReadsNs`
and `LoadTableInv.noSPE`) for the 11 remaining scalar GPR load forms beyond `Ldr*ImmU` and
`LdpOffset` (D1760 B1-WS4):
* Unscaled-offset single loads: **`LDUR`, `LDURB`, `LDURH`, `LDURSB`, `LDURSH`, `LDURSW`**.
* Pre/post-index single loads with writeback: **`LDR` (pre-index), `LDR` (post-index)**.
* Pre/post-index load-pair with writeback: **`LDP` (pre-index), `LDP` (post-index)**.
* Signed-word load-pair: **`LDPSW` (offset)**.

All `Mem_read` / `Mem_read__1` obligations are **DISCHARGED** from the Sail model via
`Release.TwoRun.memRead_spairAtE_discharged`, `Release.TwoRun.memRead_two_spairAtE_discharged`, and
`Release.TwoRun.memReadP_spairAtE_discharged`. Writeback (`wbTail`) preserves the base register
(`Rn` / `SP_EL0`) as public with zero extra register drops.
-/

public section
namespace IsaWitness.Release.Export.TwoRunLoadExtDischarged
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStepLoadStoreSingle IsaWitness.Release.FormsStep.LoadStorePair
set_option autoImplicit false

private theorem pc_pub_xFp {pub : List Loc} {pubMem : Nat → Prop}
    (hpc : Loc.field ._PC ∈ pub) (Rt : BitVec 5) :
    Loc.field ._PC ∈ ((aluLab pub pubMem).drop (Impl.LdstKit.xFp Rt)).pub := by
  simp only [Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  exact ⟨hpc, fun w hw => xFp_misses (fun _ e => by cases e) w hw⟩

private theorem pc_pub_xFp2 {pub : List Loc} {pubMem : Nat → Prop}
    (hpc : Loc.field ._PC ∈ pub) (Rt Rt2 : BitVec 5) :
    Loc.field ._PC ∈ (((aluLab pub pubMem).drop (Impl.LdstKit.xFp Rt)).drop
      (Impl.LdstKit.xFp Rt2)).pub := by
  simp only [Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  exact ⟨⟨hpc, fun w hw => xFp_misses (fun _ e => by cases e) w hw⟩,
    fun w hw => xFp_misses (fun _ e => by cases e) w hw⟩

private theorem loadTableInv_base (r₀ : Regs) (pubMem : Nat → Prop) (Rn : BitVec 5)
    (w : BitVec 64) (s : State) (h : LoadTableInv r₀ pubMem s) :
    LoadTableInv r₀ pubMem { s with regs :=
      if Rn.toNat = 31 then { s.regs with SP_EL0 := w }
      else Impl.Forms.AddSubShift.writeX64 Rn w s.regs } := by
  split
  · exact loadTableInv_setSP r₀ pubMem w s h
  · exact loadTableInv_writeX64 r₀ pubMem Rn w s h

private theorem wbLoad_discharged_ns {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (D : Bool → d.Fields → Prog) (ks : List Nat)
    (hc : d.cases = Impl.EodCases.cases D f.seeIndex ks)
    (l1 l2 : Nat) (dsz regsz : d.Fields → Nat) (signed post : Bool)
    (Rn Rt : d.Fields → BitVec 5) (offset : d.Fields → BitVec 64)
    (overlap tc : d.Fields → Bool) (wbOf wbUOf : Bool → Bool)
    (hD : ∀ b x, D b x = Impl.LdstKit.wbOverlapLD b (overlap x) (fun wb wbU =>
      Impl.LdstKit.loadProg l1 l2 (dsz x) (regsz x) signed (Rn x) (Rt x) (offset x) post
        (wbOf wb) (wbUOf wbU) (tc x)))
    (hsz : ∀ x, Impl.LdstKit.dbytes (dsz x) = 1 ∨ Impl.LdstKit.dbytes (dsz x) = 2 ∨
      Impl.LdstKit.dbytes (dsz x) = 4 ∨ Impl.LdstKit.dbytes (dsz x) = 8)
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : d.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady f s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt
        (let b := if (Rn x).toNat = 31 then s.regs.SP_EL0
                  else Impl.Forms.AddSubShift.rd64 (Rn x) s.regs
         if post then b else b + offset x)
        (Impl.LdstKit.dbytes (dsz x)) (tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hundefM : ∀ wb wbU, wbOf wb = true → wbUOf wbU = true →
      SUndefPair gradeEraseValue
        ((⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ : SLab).drop (Impl.LdstKit.xFp (Rt x))))
    (hready : ReadyPub pub (UserReady f))
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady f s ∧
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp (Rt x))).pub pubMem cardInv := by
  let S : SLab := ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
  refine twoRunStepFullP_of_spairE_cardInv (S := S) (E := FaultPostRel pubMem)
    (S' := S.drop (Impl.LdstKit.xFp (Rt x))) hcard hcard_step (pc_pub_xFp hpc _)
    (sReadyPub_of_readyPub hready) ?_
  intro s s' hu hu' hs
  refine swbLoad_decode_pair_at_ns d hl hstep D ks hc l1 l2 dsz regsz signed post
    Rn Rt offset overlap tc wbOf wbUOf hD real x
    (fun _ _ h => faultPostRel_of_slow h) (fun _ _ h => faultPostRel_of_slow h)
    hf hsys (Or.inr fun s h => h.noSPE)
    (loadTableInv_occIndep r₀ pubMem) (loadTableInv_see r₀ pubMem f.seeIndex)
    (fun u hu htrue => absurd (hu.noSPE.symm.trans htrue) (by decide)) ?_ hexc hundef hundefM
    hRn (loadTableInv_writeX64 r₀ pubMem (Rt x))
    (loadTableInv_base r₀ pubMem (Rn x)) pc hu hu' hs
  intro va acc hacc u u' huu hva
  have hRnEq : (if (Rn x).toNat = 31 then u.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u.regs) =
      (if (Rn x).toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u'.regs) := by
    split
    · exact Forms.TwoRun.sp_agree_ns (fun l hl => huu.1.regs l (hsys l hl))
    · exact Forms.TwoRun.rd64_low hRn u u' huu.1
  have hva' : va = (let b := if (Rn x).toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u'.regs
      if post then b else b + offset x) := hva.trans (by simp [hRnEq])
  exact memRead_spairAtE_discharged hctl hsee va (Impl.LdstKit.dbytes (dsz x)) (tc x)
    (hsz x) acc hacc huu (hva ▸ haligned u huu.2.1) (hva' ▸ haligned u' huu.2.2)

private theorem pairLoad_discharged_ns {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (D : Bool → d.Fields → Prog)
    (hc : d.cases = Impl.EodCases.cases D f.seeIndex [])
    (dsz : d.Fields → Nat) (Rn Rt Rt2 : d.Fields → BitVec 5)
    (offset : d.Fields → BitVec 64) (ovWB ovLDP tc : d.Fields → Bool) (post wb0 : Bool)
    (hD : ∀ b x, D b x = Impl.LdstKit.pairOverlapLD b (ovWB x) (ovLDP x) wb0
      (fun rtU wbU wb => Impl.LdstKit.pairLoadProg (dsz x) false (Rn x) (Rt x) (Rt2 x)
        (offset x) post wb wbU rtU (tc x)))
    (hn : ∀ x, Impl.LdstKit.pbytes2 (dsz x) = 8 ∨ Impl.LdstKit.pbytes2 (dsz x) = 16)
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {cardInv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : d.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady f s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      PairAlignedInScopeAt
        (let b := if (Rn x).toNat = 31 then s.regs.SP_EL0
                  else Impl.Forms.AddSubShift.rd64 (Rn x) s.regs
         if !post then b + offset x else b)
        (Impl.LdstKit.pbytes2 (dsz x)) (tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hundefM : SUndefPair gradeEraseValue
      (((⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ : SLab).drop
        (Impl.LdstKit.xFp (Rt x))).drop (Impl.LdstKit.xFp (Rt2 x))))
    (hready : ReadyPub pub (UserReady f))
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady f s ∧
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t)
      pub pubMem
      (((aluLab pub pubMem).drop (Impl.LdstKit.xFp (Rt x))).drop
        (Impl.LdstKit.xFp (Rt2 x))).pub
      pubMem cardInv := by
  let S : SLab := ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
  refine twoRunStepFullP_of_spairE_cardInv (S := S) (E := FaultPostRel pubMem)
    (S' := (S.drop (Impl.LdstKit.xFp (Rt x))).drop (Impl.LdstKit.xFp (Rt2 x)))
    hcard hcard_step (pc_pub_xFp2 hpc _ _) (sReadyPub_of_readyPub hready) ?_
  intro s s' hu hu' hs
  refine spairLoad_decode_pair_at_ns d hl hstep D hc dsz Rn Rt Rt2 offset ovWB ovLDP tc post wb0
    hD real x (fun _ _ h => faultPostRel_of_slow h) (fun _ _ h => faultPostRel_of_slow h)
    hf hsys (Or.inr fun s h => h.noSPE) (fun s h => (h.memPrem s h.baseline).lse2)
    (loadTableInv_occIndep r₀ pubMem) (loadTableInv_see r₀ pubMem f.seeIndex)
    (fun u hu htrue => absurd (hu.noSPE.symm.trans htrue) (by decide)) ?_ hexc hundef hundefM
    hRn (loadTableInv_writeX64 r₀ pubMem (Rt x))
    (loadTableInv_writeX64 r₀ pubMem (Rt2 x)) (loadTableInv_base r₀ pubMem (Rn x))
    pc hu hu' hs
  intro va acc hacc u u' huu hva
  have hRnEq : (if (Rn x).toNat = 31 then u.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u.regs) =
      (if (Rn x).toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u'.regs) := by
    split
    · exact Forms.TwoRun.sp_agree_ns (fun l hl => huu.1.regs l (hsys l hl))
    · exact Forms.TwoRun.rd64_low hRn u u' huu.1
  have hva' : va = (let b := if (Rn x).toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 (Rn x) u'.regs
      if !post then b + offset x else b) := hva.trans (by simp [hRnEq])
  exact memReadP_spairAtE_discharged hctl hsee va (Impl.LdstKit.pbytes2 (dsz x)) (tc x)
    (hn x) acc hacc huu (hva ▸ haligned u huu.2.1) (hva' ▸ haligned u' huu.2.2)

/-! ## Unscaled-offset single loads (`LDUR`, `LDURB`, `LDURH`, `LDURSB`, `LDURSH`, `LDURSW`) -/

theorem ldur_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.Ldur.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.Ldur.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldur.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.Ldur.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.Ldur.dsz x))
        (Impl.Forms.LoadStore.Ldur.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.Ldur.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.Ldur.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldur.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  wbLoad_discharged_ns Impl.Forms.LoadStore.Ldur.data rfl step_Ldur
    Impl.Forms.LoadStore.Ldur.D [4616, 4617, 4618] rfl 4614 4615
    Impl.Forms.LoadStore.Ldur.dsz Impl.Forms.LoadStore.Ldur.regsz false false
    (fun y => y.Rn) (fun y => y.Rt) Impl.Forms.LoadStore.Ldur.offset
    (fun _ => false) Impl.Forms.LoadStore.Ldur.tc (fun _ => false) (fun _ => false)
    (fun _ _ => rfl) (fun y => by unfold Impl.Forms.LoadStore.Ldur.dsz; split <;> decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef
    (fun _ _ h => by cases h) hready hRn

theorem ldurb_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.Ldurb.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.Ldurb.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldurb.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.Ldurb.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.Ldurb.dsz x))
        (Impl.Forms.LoadStore.Ldurb.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.Ldurb.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.Ldurb.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldurb.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  wbLoad_discharged_ns Impl.Forms.LoadStore.Ldurb.data rfl step_Ldurb
    Impl.Forms.LoadStore.Ldurb.D [4619, 4620, 4621] rfl 4614 4615
    Impl.Forms.LoadStore.Ldurb.dsz Impl.Forms.LoadStore.Ldurb.regsz false false
    (fun y => y.Rn) (fun y => y.Rt) Impl.Forms.LoadStore.Ldurb.offset
    (fun _ => false) Impl.Forms.LoadStore.Ldurb.tc (fun _ => false) (fun _ => false)
    (fun _ _ => rfl) (fun _ => by unfold Impl.Forms.LoadStore.Ldurb.dsz; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef
    (fun _ _ h => by cases h) hready hRn

theorem ldurh_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.Ldurh.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.Ldurh.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldurh.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.Ldurh.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.Ldurh.dsz x))
        (Impl.Forms.LoadStore.Ldurh.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.Ldurh.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.Ldurh.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldurh.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  wbLoad_discharged_ns Impl.Forms.LoadStore.Ldurh.data rfl step_Ldurh
    Impl.Forms.LoadStore.Ldurh.D [4622, 4623, 4624] rfl 4614 4615
    Impl.Forms.LoadStore.Ldurh.dsz Impl.Forms.LoadStore.Ldurh.regsz false false
    (fun y => y.Rn) (fun y => y.Rt) Impl.Forms.LoadStore.Ldurh.offset
    (fun _ => false) Impl.Forms.LoadStore.Ldurh.tc (fun _ => false) (fun _ => false)
    (fun _ _ => rfl) (fun _ => by unfold Impl.Forms.LoadStore.Ldurh.dsz; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef
    (fun _ _ h => by cases h) hready hRn

theorem ldursb_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.Ldursb.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.Ldursb.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldursb.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.Ldursb.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.Ldursb.dsz x))
        (Impl.Forms.LoadStore.Ldursb.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.Ldursb.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.Ldursb.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldursb.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  wbLoad_discharged_ns Impl.Forms.LoadStore.Ldursb.data rfl step_Ldursb
    Impl.Forms.LoadStore.Ldursb.D [4625, 4626, 4627] rfl 4614 4615
    Impl.Forms.LoadStore.Ldursb.dsz Impl.Forms.LoadStore.Ldursb.regsz true false
    (fun y => y.Rn) (fun y => y.Rt) Impl.Forms.LoadStore.Ldursb.offset
    (fun _ => false) Impl.Forms.LoadStore.Ldursb.tc (fun _ => false) (fun _ => false)
    (fun _ _ => rfl) (fun _ => by unfold Impl.Forms.LoadStore.Ldursb.dsz; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef
    (fun _ _ h => by cases h) hready hRn

theorem ldursh_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.Ldursh.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.Ldursh.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldursh.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.Ldursh.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.Ldursh.dsz x))
        (Impl.Forms.LoadStore.Ldursh.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.Ldursh.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.Ldursh.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldursh.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  wbLoad_discharged_ns Impl.Forms.LoadStore.Ldursh.data rfl step_Ldursh
    Impl.Forms.LoadStore.Ldursh.D [4628, 4629, 4630] rfl 4614 4615
    Impl.Forms.LoadStore.Ldursh.dsz Impl.Forms.LoadStore.Ldursh.regsz true false
    (fun y => y.Rn) (fun y => y.Rt) Impl.Forms.LoadStore.Ldursh.offset
    (fun _ => false) Impl.Forms.LoadStore.Ldursh.tc (fun _ => false) (fun _ => false)
    (fun _ _ => rfl) (fun _ => by unfold Impl.Forms.LoadStore.Ldursh.dsz; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef
    (fun _ _ h => by cases h) hready hRn

theorem ldursw_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.Ldursw.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.Ldursw.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldursw.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.Ldursw.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.Ldursw.dsz x))
        (Impl.Forms.LoadStore.Ldursw.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.Ldursw.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.Ldursw.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.Ldursw.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  wbLoad_discharged_ns Impl.Forms.LoadStore.Ldursw.data rfl step_Ldursw
    Impl.Forms.LoadStore.Ldursw.D [4631, 4632, 4633] rfl 4614 4615
    Impl.Forms.LoadStore.Ldursw.dsz Impl.Forms.LoadStore.Ldursw.regsz true false
    (fun y => y.Rn) (fun y => y.Rt) Impl.Forms.LoadStore.Ldursw.offset
    (fun _ => false) Impl.Forms.LoadStore.Ldursw.tc (fun _ => false) (fun _ => false)
    (fun _ _ => rfl) (fun _ => by unfold Impl.Forms.LoadStore.Ldursw.dsz; decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef
    (fun _ _ h => by cases h) hready hRn

/-! ## Pre/post-index single loads (`LDR` pre-index, `LDR` post-index) -/

theorem ldrImmPre_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.LdrImmPre.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrImmPre.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrImmPre.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdrImmPre.offset x)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrImmPre.dsz x)) true s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hundefM : SUndefPair gradeEraseValue
      ((⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ : SLab).drop (Impl.LdstKit.xFp x.Rt)))
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrImmPre.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrImmPre.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrImmPre.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  wbLoad_discharged_ns Impl.Forms.LoadStore.LdrImmPre.data rfl step_LdrImmPre
    Impl.Forms.LoadStore.LdrImmPre.D [4468, 4469, 4470] rfl 4463 4464
    Impl.Forms.LoadStore.LdrImmPre.dsz Impl.Forms.LoadStore.LdrImmPre.regsz false false
    (fun y => y.Rn) (fun y => y.Rt) Impl.Forms.LoadStore.LdrImmPre.offset
    Impl.Forms.LoadStore.LdrImmPre.overlap (fun _ => true) id id
    (fun _ _ => rfl) (fun y => by unfold Impl.Forms.LoadStore.LdrImmPre.dsz; split <;> decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef
    (fun _ _ _ _ => hundefM) hready hRn

theorem ldrImmPost_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.LdrImmPost.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdrImmPost.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrImmPost.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt (if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs)
        (Impl.LdstKit.dbytes (Impl.Forms.LoadStore.LdrImmPost.dsz x)) true s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hundefM : SUndefPair gradeEraseValue
      ((⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ : SLab).drop (Impl.LdstKit.xFp x.Rt)))
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdrImmPost.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdrImmPost.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdrImmPost.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem ((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem cardInv :=
  wbLoad_discharged_ns Impl.Forms.LoadStore.LdrImmPost.data rfl step_LdrImmPost
    Impl.Forms.LoadStore.LdrImmPost.D [4465, 4466, 4467] rfl 4463 4464
    Impl.Forms.LoadStore.LdrImmPost.dsz Impl.Forms.LoadStore.LdrImmPost.regsz false true
    (fun y => y.Rn) (fun y => y.Rt) Impl.Forms.LoadStore.LdrImmPost.offset
    Impl.Forms.LoadStore.LdrImmPost.overlap (fun _ => true) id id
    (fun _ _ => rfl) (fun y => by unfold Impl.Forms.LoadStore.LdrImmPost.dsz; split <;> decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef
    (fun _ _ _ _ => hundefM) hready hRn

/-! ## Pre/post-index load-pair (`LDP` pre-index, `LDP` post-index) and `LDPSW` (offset) -/

theorem ldpPre_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.LdpPre.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdpPre.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpPre.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      PairAlignedInScopeAt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) + Impl.Forms.LoadStore.LdpPre.offset x)
        (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpPre.dsz x))
        (Impl.Forms.LoadStore.LdpPre.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hundefM : SUndefPair gradeEraseValue
      (((⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ : SLab).drop
        (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)))
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdpPre.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdpPre.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpPre.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem
      (((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)).pub
      pubMem cardInv :=
  pairLoad_discharged_ns Impl.Forms.LoadStore.LdpPre.data rfl step_LdpPre
    Impl.Forms.LoadStore.LdpPre.D rfl Impl.Forms.LoadStore.LdpPre.dsz
    (fun y => y.Rn) (fun y => y.Rt) (fun y => y.Rt2) Impl.Forms.LoadStore.LdpPre.offset
    Impl.Forms.LoadStore.LdpPre.ovWB Impl.Forms.LoadStore.LdpPre.ovLDP
    Impl.Forms.LoadStore.LdpPre.tc false true (fun _ _ => rfl)
    (fun y => by unfold Impl.Forms.LoadStore.LdpPre.dsz Impl.LdstKit.pbytes2 Impl.LdstKit.pbytes;
                 split <;> decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hundefM hready hRn

theorem ldpPost_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.LdpPost.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdpPost.form s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpPost.data.encode x) : SailM Unit)
        s = .ok () t → cardInv t)
    (haligned : ∀ s, LoadTableInv r₀ pubMem s →
      PairAlignedInScopeAt (if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs)
        (Impl.LdstKit.pbytes2 (Impl.Forms.LoadStore.LdpPost.dsz x))
        (Impl.Forms.LoadStore.LdpPost.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hundefM : SUndefPair gradeEraseValue
      (((⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ : SLab).drop
        (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)))
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdpPost.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdpPost.form s ∧
        (__DecodeA64 (real := real) pc (Impl.Forms.LoadStore.LdpPost.data.encode x) : SailM Unit)
          s = .ok () t)
      pub pubMem
      (((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)).pub
      pubMem cardInv :=
  pairLoad_discharged_ns Impl.Forms.LoadStore.LdpPost.data rfl step_LdpPost
    Impl.Forms.LoadStore.LdpPost.D rfl Impl.Forms.LoadStore.LdpPost.dsz
    (fun y => y.Rn) (fun y => y.Rt) (fun y => y.Rt2) Impl.Forms.LoadStore.LdpPost.offset
    Impl.Forms.LoadStore.LdpPost.ovWB Impl.Forms.LoadStore.LdpPost.ovLDP
    Impl.Forms.LoadStore.LdpPost.tc true true (fun _ _ => rfl)
    (fun y => by unfold Impl.Forms.LoadStore.LdpPost.dsz Impl.LdstKit.pbytes2 Impl.LdstKit.pbytes;
                 split <;> decide)
    hf hpc hsee hsys hctl hcard real pc x hcard_step haligned hexc hundef hundefM hready hRn

theorem ldpswOffset_twoRunFull_discharged_ns {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs}
    {cardInv : State → Prop} (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsee : Loc.bInt .SEE ∈ pub) (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hcard : ∀ s, cardInv s → NoBti s.regs ∧ LoadTableInv r₀ pubMem s)
    (real : Type) [SailReal real] (pc : Int) (x : Impl.Forms.LoadStore.LdpswOffset.Fields)
    (hcard_step : ∀ s t, cardInv s → UserReady Impl.Forms.LoadStore.LdpswOffset.form s →
      (__DecodeA64 (real := real) pc
        (Impl.Forms.LoadStore.LdpswOffset.data.encode x) : SailM Unit) s = .ok () t → cardInv t)
    (haligned1 : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt (BitVec.addInt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) +
          Impl.Forms.LoadStore.LdpswOffset.offset x) 0)
        (Impl.LdstKit.pbytes (Impl.Forms.LoadStore.LdpswOffset.dsz x))
        (Impl.Forms.LoadStore.LdpswOffset.tc x) s)
    (haligned2 : ∀ s, LoadTableInv r₀ pubMem s →
      AlignedInScopeAt (BitVec.addInt ((if x.Rn.toNat = 31 then s.regs.SP_EL0
        else Impl.Forms.AddSubShift.rd64 x.Rn s.regs) +
          Impl.Forms.LoadStore.LdpswOffset.offset x)
          (↑(Impl.LdstKit.pbytes (Impl.Forms.LoadStore.LdpswOffset.dsz x)) : Int))
        (Impl.LdstKit.pbytes (Impl.Forms.LoadStore.LdpswOffset.dsz x))
        (Impl.Forms.LoadStore.LdpswOffset.tc x) s)
    (hexc : SPairM gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
      ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩ Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : SUndefPair gradeEraseValue ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩)
    (hready : ReadyPub pub (UserReady Impl.Forms.LoadStore.LdpswOffset.form))
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Impl.Forms.LoadStore.LdpswOffset.form s ∧
        (__DecodeA64 (real := real) pc
          (Impl.Forms.LoadStore.LdpswOffset.data.encode x) : SailM Unit) s = .ok () t)
      pub pubMem
      (((aluLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2)).pub
      pubMem cardInv := by
  let S : SLab := ⟨aluLab pub pubMem, LoadTableInv r₀ pubMem⟩
  refine twoRunStepFullP_of_spairE_cardInv (S := S) (E := FaultPostRel pubMem)
    (S' := (S.drop (Impl.LdstKit.xFp x.Rt)).drop (Impl.LdstKit.xFp x.Rt2))
    hcard hcard_step (pc_pub_xFp2 hpc _ _) (sReadyPub_of_readyPub hready) ?_
  intro s s' hu hu' hs
  refine sldpswOffset_decode_pair_at_ns step_LdpswOffset
    (fun _ _ h => faultPostRel_of_slow h) hf hsys (Or.inr fun s h => h.noSPE)
    (loadTableInv_occIndep r₀ pubMem)
    (loadTableInv_see r₀ pubMem Impl.Forms.LoadStore.LdpswOffset.form.seeIndex)
    (fun u hu htrue => absurd (hu.noSPE.symm.trans htrue) (by decide))
    real x ?_ hexc hundef hRn (loadTableInv_writeX64 r₀ pubMem x.Rt)
    (loadTableInv_writeX64 r₀ pubMem x.Rt2) pc hu hu' hs
  intro va acc hacc u u' huu hva
  have hRnEq : (if x.Rn.toNat = 31 then u.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 x.Rn u.regs) =
      (if x.Rn.toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 x.Rn u'.regs) := by
    split
    · exact Forms.TwoRun.sp_agree_ns (fun l hl => huu.1.regs l (hsys l hl))
    · exact Forms.TwoRun.rd64_low hRn u u' huu.1
  have hva' : va = (if x.Rn.toNat = 31 then u'.regs.SP_EL0
      else Impl.Forms.AddSubShift.rd64 x.Rn u'.regs) +
      Impl.Forms.LoadStore.LdpswOffset.offset x := hva.trans (by rw [hRnEq])
  exact memRead_two_spairAtE_discharged hctl hsee (BitVec.addInt va 0)
    (BitVec.addInt va (↑(Impl.LdstKit.pbytes (Impl.Forms.LoadStore.LdpswOffset.dsz x)) : Int))
    (Impl.LdstKit.pbytes (Impl.Forms.LoadStore.LdpswOffset.dsz x))
    (Impl.Forms.LoadStore.LdpswOffset.tc x)
    (by unfold Impl.Forms.LoadStore.LdpswOffset.dsz; decide) acc hacc huu
    (hva ▸ haligned1 u huu.2.1) (hva' ▸ haligned1 u' huu.2.2)
    (fun t hlt hreg => by
      have h2 := haligned2 t hlt
      rw [hreg, ← hva] at h2; exact h2)
    (fun t hlt hreg => by
      have h2 := haligned2 t hlt
      rw [hreg, ← hva'] at h2; exact h2)

end IsaWitness.Release.Export.TwoRunLoadExtDischarged
