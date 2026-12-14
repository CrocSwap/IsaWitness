/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.System.Missing11
public import IsaWitness.Cycle.Interface.S3.CensusDefs

/-!
# S3 V2 `viewQuiet_ok` and `callArgs_ok` for `Forms.System.Missing11` (D899)

Proves `ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm` (`S3FormV`) and
`CallArgs @CensusEncQV2 (fun _ => True)` for all 11 System forms in `Forms.System.Missing11`
(`dcps1/2/3`, `wfet`, `wfit`, `sys`, `sysl`, `sysp`, `mrs`, `msr_reg`, `msr_imm`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.System.Missing11
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface

public abbrev S3ViewQuiet : Prog → Prop :=
  (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)

public structure S3Valid {f : Form} (d : FormData f) : Prop where
  viewQuiet_ok : d.AllProgs S3ViewQuiet
  callArgs_ok : d.AllProgs (·.CallArgs @CensusEncQV2 (fun _ => True))

/-! ## `ViewQuietTS` helpers -/

private theorem see_disjoint :
    ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ Impl.BtiStep.seeFootprint,
      UserView.LocAlg.overlap r l = false := by
  decide

private theorem eodCases_all {F : Type} {D : Bool → F → Prog} {see : Int} {P : Prog → Prop}
    (h : ∀ b x, P (Impl.BtiStep.decodePrefix see [] (D b x))) :
    ∀ c ∈ Impl.EodCases.cases D see [], ∀ (real : Type) [Model.SailReal real] (x : F),
      P (c.prog real x) := by
  intro c hc real _ x
  rcases List.mem_cons.1 hc with rfl | hc
  · exact h false x
  rcases List.mem_cons.1 hc with rfl | hc
  · exact h true x
  cases hc

private theorem decodePrefix_vq {see : Int} {p : Prog} (hp : S3ViewQuiet p) :
    S3ViewQuiet (Impl.BtiStep.decodePrefix see [] p) :=
  Or.inl ⟨see_disjoint, hp⟩

private theorem eodW_vq {b : Bool} {k : Prog} (hk : S3ViewQuiet k) :
    S3ViewQuiet (Impl.EodCases.eodW b k) := by
  cases b with
  | false => exact hk
  | true => exact ⟨Or.inl ⟨fun _ h => h, fun _ => hk⟩, hk⟩

private theorem bumps_vq : ∀ (ks : List Nat) {p : Prog}, S3ViewQuiet p →
    S3ViewQuiet (Impl.BtiStep.bumps ks p)
  | [], _, hp => hp
  | _ :: ks, _, hp => bumps_vq ks hp

private theorem askEL2_vq {k : Bool → Prog} (hk : ∀ b, S3ViewQuiet (k b)) :
    S3ViewQuiet (Impl.SimdAccess.askEL2 k) := by
  unfold Impl.SimdAccess.askEL2 Impl.SimdAccess.testRegs
  exact ⟨⟨⟨hk true, ⟨bumps_vq _ ⟨hk true, hk false⟩, hk false⟩⟩, hk true⟩, hk false⟩

private theorem askHost_vq {k : Bool → Prog} (hk : ∀ b, S3ViewQuiet (k b)) :
    S3ViewQuiet (Impl.SimdAccess.askHost k) := by
  unfold Impl.SimdAccess.askHost Impl.SimdAccess.testRegs
  have h1 : S3ViewQuiet (Impl.SimdAccess.askEL2 fun enabled =>
      if enabled = true then .test (fun s => Impl.SimdAccess.hostBits s.regs) (k true) (k false)
      else k false) :=
    askEL2_vq fun b => by
      cases b with
      | false => exact hk false
      | true => exact ⟨hk true, hk false⟩
  exact ⟨⟨bumps_vq _ h1, bumps_vq _ h1⟩, hk false⟩

private theorem daif_vq (field : Model.PSTATEField) (crm : BitVec 4) :
    S3ViewQuiet (MsrImmediate.daif field crm) := by
  unfold MsrImmediate.daif
  have hwp : S3ViewQuiet (MsrImmediate.writePState field crm) :=
    Or.inr ⟨fun _ => trivial, fun _ => ⟨.done, .done⟩⟩
  have htrap : S3ViewQuiet (MsrImmediate.daifTrap field crm) := by
    unfold MsrImmediate.daifTrap
    refine askEL2_vq fun b => ?_
    cases b with
    | false => exact Or.inl ⟨fun _ h => h, fun _ => hwp⟩
    | true =>
      exact ⟨Or.inl ⟨fun _ h => h, fun _ => hwp⟩, Or.inl ⟨fun _ h => h, fun _ => hwp⟩⟩
  refine askHost_vq fun b => ?_
  cases b with
  | false => exact ⟨htrap, hwp⟩
  | true => exact htrap

/-! ## `CallArgs @CensusEncQV2` helpers -/

private theorem callArgs_mono {Q : ∀ {α : Type}, State → Call α → Prop} :
    ∀ {p : Prog} {G1 G2 : Model.Regs → Prop}, (∀ r, G1 r → G2 r) →
      p.CallArgs Q G2 → p.CallArgs Q G1
  | .done, _, _, _, _ => trivial
  | .setRegs _ _ k, _, _, hsub, h =>
    callArgs_mono (p := k) (fun _ => fun ⟨s, hg, hr⟩ => ⟨s, hsub _ hg, hr⟩) h
  | .bump _ k, _, _, hsub, h => callArgs_mono (p := k) hsub h
  | .skip _ k, _, _, hsub, h => callArgs_mono (p := k) hsub h
  | .peek _ k, _, _, hsub, h => fun v =>
    callArgs_mono (p := k v) (fun r => fun ⟨hg, he⟩ => ⟨hsub r hg, he⟩) (h v)
  | .choose _ _ k, _, _, hsub, h => fun v => callArgs_mono (p := k v) hsub (h v)
  | .test _ t e, _, _, hsub, ⟨ht, he⟩ =>
    ⟨callArgs_mono (p := t) (fun r => fun ⟨hg, hs⟩ => ⟨hsub r hg, hs⟩) ht,
     callArgs_mono (p := e) (fun r => fun ⟨hg, hs⟩ => ⟨hsub r hg, hs⟩) he⟩
  | .call _ k, _, _, hsub, ⟨hc, hk⟩ =>
    ⟨fun s hg => hc s (hsub _ hg),
     fun v => callArgs_mono (p := k v) (fun _ => fun ⟨s, t, hg, hr, ht⟩ =>
       ⟨s, t, hsub _ hg, hr, ht⟩) (hk v)⟩
  | .raise _, _, _, _, _ => trivial

private theorem decodePrefix_ca {see : Int} {p : Prog}
    (hp : p.CallArgs @CensusEncQV2 (fun _ => True)) :
    (Impl.BtiStep.decodePrefix see [] p).CallArgs @CensusEncQV2 (fun _ => True) := by
  unfold Impl.BtiStep.decodePrefix Impl.BtiStep.bumps
  exact callArgs_mono (p := p) (fun _ _ => trivial) hp

private theorem bte_q (s : State) :
    CensusEncQV2 s (.exc (.branchTargetException (pcBits s))) :=
  ⟨fun _ => Or.inl trivial, trivial⟩

private theorem eodW_ca_true {b : Bool} {k : Prog}
    (hk : k.CallArgs @CensusEncQV2 (fun _ => True)) :
    (Impl.EodCases.eodW b k).CallArgs @CensusEncQV2 (fun _ => True) := by
  cases b with
  | false => exact hk
  | true =>
    exact ⟨⟨fun s _ => bte_q s, fun _ => callArgs_mono (fun _ _ => trivial) hk⟩,
      callArgs_mono (fun _ _ => trivial) hk⟩

private theorem bumps_ca {G : Model.Regs → Prop} :
    ∀ (ks : List Nat) {p : Prog}, p.CallArgs @CensusEncQV2 G →
      (Impl.BtiStep.bumps ks p).CallArgs @CensusEncQV2 G
  | [], _, hp => hp
  | _ :: ks, _, hp => bumps_ca ks hp

private theorem askEL2_ca {G : Model.Regs → Prop} {k : Bool → Prog}
    (hT : (k true).CallArgs @CensusEncQV2 (fun r => G r ∧ Impl.SimdAccess.el2At r = true))
    (hF : (k false).CallArgs @CensusEncQV2 G) :
    (Impl.SimdAccess.askEL2 k).CallArgs @CensusEncQV2 G := by
  unfold Impl.SimdAccess.askEL2 Impl.SimdAccess.testRegs
  refine ⟨⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩, callArgs_mono (fun _ h => h.1) hF⟩
  · refine callArgs_mono
      (fun r ⟨⟨⟨hg, ⟨s1, hs1, h2⟩⟩, _⟩, ⟨s3, hs3, hns⟩⟩ => ?_) hT
    dsimp only at h2 hns; rw [hs1] at h2; rw [hs3] at hns
    exact ⟨hg, by simp [Impl.SimdAccess.el2At, h2, hns]⟩
  · refine bumps_ca _ ⟨?_, callArgs_mono (fun _ h => h.1.1.1.1.1) hF⟩
    refine callArgs_mono
      (fun r ⟨⟨⟨⟨⟨hg, ⟨s1, hs1, h2⟩⟩, _⟩, _⟩, ⟨s4, hs4, hsel⟩⟩, ⟨s5, hs5, hall⟩⟩ => ?_) hT
    dsimp only at h2 hsel hall; rw [hs1] at h2; rw [hs4] at hsel; rw [hs5] at hall
    exact ⟨hg, by simp [Impl.SimdAccess.el2At, h2, hsel, hall]⟩
  · exact callArgs_mono (fun _ h => h.1.1.1.1) hF
  · refine callArgs_mono (fun r ⟨⟨hg, ⟨s1, hs1, h2⟩⟩, ⟨s2, hs2, h3⟩⟩ => ?_) hT
    dsimp only at h2 h3; rw [hs1] at h2; rw [hs2] at h3
    exact ⟨hg, by simp [Impl.SimdAccess.el2At, h2, h3]⟩

private theorem askHost_ca {G : Model.Regs → Prop} {k : Bool → Prog}
    (hk : ∀ b, (k b).CallArgs @CensusEncQV2 G) :
    (Impl.SimdAccess.askHost k).CallArgs @CensusEncQV2 G := by
  unfold Impl.SimdAccess.askHost Impl.SimdAccess.testRegs
  have h1 : (Impl.SimdAccess.askEL2 fun enabled =>
      if enabled = true then .test (fun s => Impl.SimdAccess.hostBits s.regs) (k true) (k false)
      else k false).CallArgs @CensusEncQV2 G :=
    askEL2_ca
      ⟨callArgs_mono (fun _ h => h.1.1) (hk true), callArgs_mono (fun _ h => h.1.1) (hk false)⟩
      (hk false)
  exact ⟨⟨bumps_ca _ (callArgs_mono (fun _ h => h.1.1) h1),
    bumps_ca _ (callArgs_mono (fun _ h => h.1.1) h1)⟩,
    callArgs_mono (fun _ h => h.1) (hk false)⟩

private theorem sysAccessCheck_q (s : State) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (r : BitVec 1) :
    CensusEncQV2 s (.sys (.accessCheck op0 op1 crn crm op2 rt r)) :=
  ⟨fun _ => trivial, trivial⟩

private theorem sysSeq_ca {c1 c2 : Call Unit}
    (h1 : ∀ s, CensusEncQV2 s c1) (h2 : ∀ s, CensusEncQV2 s c2) (b : Bool) :
    (Impl.EodCases.eodW b (sysSeq c1 c2)).CallArgs @CensusEncQV2 (fun _ => True) :=
  eodW_ca_true ⟨fun s _ => h1 s, fun _ => ⟨fun s _ => h2 s, fun _ => trivial⟩⟩

private theorem daif_ca (field : Model.PSTATEField) (crm : BitVec 4)
    (hf : field ∈ [Model.PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr]) :
    (MsrImmediate.daif field crm).CallArgs @CensusEncQV2 (fun _ => True) := by
  unfold MsrImmediate.daif
  have hwp : ∀ G, (MsrImmediate.writePState field crm).CallArgs @CensusEncQV2 G :=
    fun _ => ⟨fun _ _ => ⟨fun _ => Or.inl hf, trivial⟩, fun _ => trivial⟩
  have htrap : (MsrImmediate.daifTrap field crm).CallArgs @CensusEncQV2 (fun _ => True) := by
    unfold MsrImmediate.daifTrap
    refine askEL2_ca ?_ ?_
    · refine ⟨?_, ?_⟩
      · refine ⟨fun s ⟨⟨_, hel2⟩, _⟩ =>
          ⟨fun _ => Or.inl ⟨Or.inr (Or.inr rfl), Or.inr ⟨rfl, hel2⟩⟩, trivial⟩, fun _ => hwp _⟩
      · refine ⟨fun s _ =>
          ⟨fun _ => Or.inl ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩, trivial⟩, fun _ => hwp _⟩
    · refine ⟨fun s _ =>
        ⟨fun _ => Or.inl ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩, trivial⟩, fun _ => hwp _⟩
  refine askHost_ca fun b => ?_
  cases b with
  | false => exact ⟨callArgs_mono (fun _ _ => trivial) htrap, hwp _⟩
  | true => exact htrap

private theorem featureGate_ca_const (feat : Model.Feature) (field : Model.PSTATEField)
    (crm : BitVec 4)
    (hf : field ∈ [Model.PSTATEField.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr]) :
    (MsrImmediate.featureGate feat field crm).CallArgs @CensusEncQV2 (fun _ => True) :=
  ⟨⟨fun _ _ => ⟨fun _ => Or.inl hf, trivial⟩, fun _ => trivial⟩, trivial⟩

private theorem featureGate_ca_sme (field : Model.PSTATEField) (crm : BitVec 4) :
    (MsrImmediate.featureGate .FEAT_SME field crm).CallArgs @CensusEncQV2 (fun _ => True) :=
  ⟨⟨fun s ⟨_, ⟨s0, hs0, hf⟩⟩ => by
      dsimp only at hf; rw [hs0] at hf; exact ⟨fun _ => Or.inr hf, trivial⟩,
    fun _ => trivial⟩, trivial⟩

/-! ## Generic builders for Dcps / TimedWait / SysSeq -/

private theorem dcps_s3 (target : BitVec 2) {f : Form} {F : Type} (enc : F → BitVec 32) :
    S3Valid (f := f)
      { Fields := F, encode := enc
        cases := Impl.EodCases.cases (fun b _ => debugChangeBody target b) f.seeIndex []
        reads := Impl.BtiStep.btiReads, lawful := false, writes := [.bInt .SEE]
        calls := [.branchTargetException, .debug], choices := [], raises := true
        raiseKinds := [.undefined], invisible := [] } where
  viewQuiet_ok := eodCases_all fun _ _ => decodePrefix_vq
    ⟨eodW_vq (Or.inl ⟨fun _ h => h, fun _ => trivial⟩), eodW_vq trivial⟩
  callArgs_ok := eodCases_all fun b _ => decodePrefix_ca (by
    refine ⟨?_, ?_⟩
    · cases b with
      | false =>
        refine ⟨fun s ⟨_, ⟨s0, hs0, hh⟩⟩ => ?_, fun _ => trivial⟩
        dsimp only at hh; rw [hs0] at hh
        exact ⟨fun _ => hh, trivial⟩
      | true =>
        refine ⟨⟨fun s _ => bte_q s, fun _ => ⟨fun s ⟨s1, _, ⟨⟨_, ⟨s0, hs0, hh⟩⟩,
            ⟨s2, hs2, hbf⟩⟩, _, _⟩ => ?_, fun _ => trivial⟩⟩,
          ⟨fun s ⟨⟨_, ⟨s0, hs0, hh⟩⟩, _⟩ => by
            dsimp only at hh; rw [hs0] at hh; exact ⟨fun _ => hh, trivial⟩,
           fun _ => trivial⟩⟩
        have h1 : haltedAt s1.regs = true := hs0 ▸ hh
        have h2 : btiFault s2 = true := hbf
        unfold btiFault at h2
        rw [hs2, h1] at h2
        simp at h2
    · exact callArgs_mono (fun _ _ => trivial) (eodW_ca_true trivial))

private theorem timedWait_s3 (interrupt : Bool) {f : Form} {F : Type}
    (enc : F → BitVec 32) (getRd : F → BitVec 5) :
    S3Valid (f := f)
      { Fields := F, encode := enc
        cases := Impl.EodCases.cases (fun b x => .test (fun s => featureAt s.regs .FEAT_WFxT)
          (Impl.EodCases.eodW b (timedWaitProg interrupt (getRd x)))
          (Impl.EodCases.eodW b undefinedExit)) f.seeIndex []
        reads := timedWaitReads, lawful := false, writes := [.bInt .SEE]
        calls := [.branchTargetException, .timedWait], choices := [514], raises := true
        raiseKinds := [.undefined, .exceptionTaken], invisible := [] } where
  viewQuiet_ok := eodCases_all fun _ _ => decodePrefix_vq
    ⟨eodW_vq fun _ => ⟨fun skip => by
        cases skip with
        | false => exact Or.inl ⟨fun _ h => h, fun _ => trivial⟩
        | true => exact trivial,
      Or.inl ⟨fun _ h => h, fun _ => trivial⟩⟩, eodW_vq trivial⟩
  callArgs_ok := eodCases_all fun b _ => decodePrefix_ca
    ⟨callArgs_mono (fun _ _ => trivial) (eodW_ca_true fun _ =>
      ⟨fun skip => by
        cases skip with
        | false => exact ⟨fun _ _ => ⟨fun _ => trivial, trivial⟩, fun _ => trivial⟩
        | true => exact trivial,
       ⟨fun _ _ => ⟨fun _ => trivial, trivial⟩, fun _ => trivial⟩⟩),
     callArgs_mono (fun _ _ => trivial) (eodW_ca_true trivial)⟩

private theorem sysSeq_s3 {f : Form} {F : Type} (enc : F → BitVec 32)
    (c1 c2 : F → Call Unit) (hterm : ∀ x, ¬ PartTakenTerm (c1 x))
    (hvq2 : ∀ x, S3ViewQuiet (.call (fun _ => c2 x) fun _ => .done))
    (hq1 : ∀ x s, CensusEncQV2 s (c1 x)) (hq2 : ∀ x s, CensusEncQV2 s (c2 x)) :
    S3Valid (f := f)
      { Fields := F, encode := enc
        cases := Impl.EodCases.cases
          (fun b x => Impl.EodCases.eodW b (sysSeq (c1 x) (c2 x))) f.seeIndex []
        reads := Impl.BtiStep.btiReads, lawful := false, writes := [.bInt .SEE]
        calls := [.branchTargetException, .sys], choices := [], raises := false
        raiseKinds := [], invisible := [] } where
  viewQuiet_ok := eodCases_all fun _ x => decodePrefix_vq
    (eodW_vq (Or.inl ⟨fun _ => hterm x, fun _ => hvq2 x⟩))
  callArgs_ok := eodCases_all fun b x => decodePrefix_ca (sysSeq_ca (hq1 x) (hq2 x) b)

/-! ## The 11 `S3Valid` theorems -/

public section

theorem Dcps1.s3_ok : S3Valid Dcps1.data := dcps_s3 1#2 Dcps1.encode
theorem Dcps2.s3_ok : S3Valid Dcps2.data := dcps_s3 2#2 Dcps2.encode
theorem Dcps3.s3_ok : S3Valid Dcps3.data := dcps_s3 3#2 Dcps3.encode
theorem Wfet.s3_ok : S3Valid Wfet.data := timedWait_s3 false Wfet.encode (·.rd)
theorem Wfit.s3_ok : S3Valid Wfit.data := timedWait_s3 true Wfit.encode (·.rd)

theorem Sys.s3_ok : S3Valid Sys.data :=
  sysSeq_s3 Sys.encode _ _ (fun _ h => h)
    (fun _ => Or.inl ⟨fun _ h => h, fun _ => trivial⟩)
    (fun _ s => sysAccessCheck_q s _ _ _ _ _ _ _)
    (fun x _ => ⟨fun hnd => ⟨rfl, ⟨by omega, by have := x.rt.isLt; omega⟩, hnd⟩, trivial⟩)

theorem Sysl.s3_ok : S3Valid Sysl.data :=
  sysSeq_s3 Sysl.encode _ _ (fun _ h => h)
    (fun _ => Or.inl ⟨fun _ h => h, fun _ => trivial⟩)
    (fun _ s => sysAccessCheck_q s _ _ _ _ _ _ _)
    (fun x _ => ⟨fun hnd => ⟨rfl, ⟨by omega, by have := x.rt.isLt; omega⟩, hnd⟩, trivial⟩)

theorem Sysp.s3_ok : S3Valid Sysp.data where
  viewQuiet_ok := eodCases_all fun _ x => decodePrefix_vq
    ⟨eodW_vq (by
      split
      · exact trivial
      · exact Or.inl ⟨fun _ h => h, fun _ => Or.inl ⟨fun _ h => h, fun _ => trivial⟩⟩),
     eodW_vq trivial⟩
  callArgs_ok := eodCases_all fun b x => decodePrefix_ca
    ⟨callArgs_mono (fun _ _ => trivial) (eodW_ca_true (by
      split
      · exact trivial
      · exact ⟨fun s _ => sysAccessCheck_q s _ _ _ _ _ _ _,
          fun _ => ⟨fun _ _ => ⟨fun hnd => hnd, trivial⟩, fun _ => trivial⟩⟩)),
     callArgs_mono (fun _ _ => trivial) (eodW_ca_true trivial)⟩

theorem Mrs.s3_ok : S3Valid Mrs.data :=
  sysSeq_s3 Mrs.encode _ _ (fun _ h => h)
    (fun _ => Or.inr ⟨fun _ => trivial, fun _ => ⟨.done, .done⟩⟩)
    (fun _ s => sysAccessCheck_q s _ _ _ _ _ _ _)
    (fun x _ => ⟨fun _ => ⟨by omega, by have := x.rt.isLt; omega⟩,
      ⟨⟨by have := x.o0.isLt; omega, by have := x.o0.isLt; omega⟩,
       ⟨by omega, by have := x.op1.isLt; omega⟩,
       ⟨by omega, by have := x.crn.isLt; omega⟩,
       ⟨by omega, by have := x.crm.isLt; omega⟩,
       ⟨by omega, by have := x.op2.isLt; omega⟩⟩⟩)

theorem Msr.s3_ok : S3Valid Msr.data :=
  sysSeq_s3 Msr.encode _ _ (fun _ h => h)
    (fun _ => Or.inr ⟨fun _ => trivial, fun _ => ⟨.done, .done⟩⟩)
    (fun _ s => sysAccessCheck_q s _ _ _ _ _ _ _)
    (fun x _ => ⟨fun _ => ⟨by omega, by have := x.rt.isLt; omega⟩,
      ⟨⟨by have := x.o0.isLt; omega, by have := x.o0.isLt; omega⟩,
       ⟨by omega, by have := x.op1.isLt; omega⟩,
       ⟨by omega, by have := x.crn.isLt; omega⟩,
       ⟨by omega, by have := x.crm.isLt; omega⟩,
       ⟨by omega, by have := x.op2.isLt; omega⟩⟩⟩)

theorem MsrImmediate.s3_ok : S3Valid MsrImmediate.data where
  viewQuiet_ok := eodCases_all fun _ x => decodePrefix_vq (by
    unfold MsrImmediate.body
    cases MsrImmediate.routingError x
    · refine eodW_vq (Or.inl ⟨fun _ h => h, fun _ => ?_⟩)
      unfold MsrImmediate.continuation
      split
      · unfold MsrImmediate.selected
        split
        · exact ⟨Or.inr ⟨fun _ => trivial, fun _ => ⟨.done, .done⟩⟩, trivial⟩
        · exact ⟨Or.inr ⟨fun _ => trivial, fun _ => ⟨.done, .done⟩⟩, trivial⟩
        · split
          · exact ⟨Or.inr ⟨fun _ => trivial, fun _ => ⟨.done, .done⟩⟩, trivial⟩
          · split
            · exact ⟨Or.inr ⟨fun _ => trivial, fun _ => ⟨.done, .done⟩⟩, trivial⟩
            · split
              · exact ⟨Or.inr ⟨fun _ => trivial, fun _ => ⟨.done, .done⟩⟩, trivial⟩
              · exact trivial
        · exact ⟨Or.inr ⟨fun _ => trivial, fun _ => ⟨.done, .done⟩⟩, trivial⟩
        · exact daif_vq _ _
        · exact daif_vq _ _
        · exact trivial
      · exact trivial
    · exact trivial)
  callArgs_ok := eodCases_all fun b x => decodePrefix_ca (by
    unfold MsrImmediate.body
    cases MsrImmediate.routingError x
    · refine eodW_ca_true ⟨fun s _ => sysAccessCheck_q s _ _ _ _ _ _ _, fun _ => ?_⟩
      refine callArgs_mono (fun _ _ => trivial) ?_
      unfold MsrImmediate.continuation
      split
      · unfold MsrImmediate.selected
        split
        · exact featureGate_ca_const _ _ _ (by simp)
        · exact featureGate_ca_const _ _ _ (by simp)
        · split
          · exact featureGate_ca_sme _ _
          · split
            · exact featureGate_ca_sme _ _
            · split
              · exact featureGate_ca_sme _ _
              · exact trivial
        · exact featureGate_ca_const _ _ _ (by simp)
        · exact daif_ca _ _ (by simp)
        · exact daif_ca _ _ (by simp)
        · exact trivial
      · exact trivial
    · exact trivial)

end

end IsaWitness.Forms.System.Missing11
