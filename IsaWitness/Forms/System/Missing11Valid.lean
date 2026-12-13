/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.System.Missing11

/-!
# Structural `FormValid` fields for `Forms.System.Missing11` (D899)

Proves `lawful_fp`, `invisible_sub`, `covers`, `writes_ok`, `calls_ok`, `choices_ok`,
`raises_ok`, `raiseKinds_ok`, `drawsSafe_ok`, and `framesOk` for all 11 System forms in
`Forms.System.Missing11` (`dcps1/2/3`, `wfet`, `wfit`, `sys`, `sysl`, `sysp`, `mrs`,
`msr_reg`, `msr_imm`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.System.Missing11
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Impl

private theorem seeFrames (see : Int) (_s : State) :
    BtiStep.seeFootprint.Frames (fun r => Model.Register.SEE.set see r) := by
  intro r
  have hbank :
      (fun k => if k = Model.Bank_Int.SEE then r.bank_Int Model.Bank_Int.SEE
        else if k = Model.Bank_Int.SEE then see else r.bank_Int k) = r.bank_Int := by
    funext k
    by_cases h : k = Model.Bank_Int.SEE
    · subst h; simp
    · simp [h]
  change { r with bank_Int :=
      fun k => if k = Model.Bank_Int.SEE then r.bank_Int Model.Bank_Int.SEE
        else if k = Model.Bank_Int.SEE then see else r.bank_Int k } = r
  rw [hbank]

private structure CtrlClosed (P : Prog → Prop) : Prop where
  test : ∀ {c t e}, P t → P e → P (.test c t e)
  bump : ∀ {site k}, P k → P (.bump site k)

private theorem bumps_closed {P : Prog → Prop} (hC : CtrlClosed P) :
    ∀ {ks : List Nat} {p : Prog}, P p → P (BtiStep.bumps ks p)
  | [], _, hp => hp
  | _ :: _, _, hp => hC.bump (bumps_closed hC hp)

private theorem askEL2_closed {P : Prog → Prop} (hC : CtrlClosed P) {k : Bool → Prog}
    (hk : ∀ b, P (k b)) : P (SimdAccess.askEL2 k) := by
  unfold SimdAccess.askEL2 SimdAccess.testRegs
  exact hC.test
    (hC.test
      (hC.bump (hC.test (hk true)
        (hC.test (bumps_closed hC (hC.test (hk true) (hk false))) (hk false))))
      (hk true))
    (hk false)

private theorem askHost_closed {P : Prog → Prop} (hC : CtrlClosed P) {k : Bool → Prog}
    (hk : ∀ b, P (k b)) : P (SimdAccess.askHost k) := by
  unfold SimdAccess.askHost SimdAccess.testRegs
  have h1 : P (SimdAccess.askEL2 fun enabled =>
      if enabled = true then .test (fun s => SimdAccess.hostBits s.regs) (k true) (k false)
      else k false) :=
    askEL2_closed hC fun b => by
      cases b with
      | false => exact hk false
      | true => exact hC.test (hk true) (hk false)
  exact hC.test (hC.test (hC.bump (bumps_closed hC h1)) (bumps_closed hC h1)) (hk false)

private theorem cc_writes (ws : Footprint) : CtrlClosed (·.Writes ws) :=
  ⟨.test, .bump⟩

private theorem cc_calls (cs : List CallKind) : CtrlClosed (·.Calls cs) :=
  ⟨.test, .bump⟩

private theorem cc_choices (ks : List Nat) : CtrlClosed (·.ChoiceSites ks) :=
  ⟨.test, .bump⟩

private theorem cc_raises (rks : List RaiseKind) : CtrlClosed (·.Raises rks) :=
  ⟨.test, .bump⟩

private theorem cc_drawsSafe : CtrlClosed (·.DrawsSafe) :=
  ⟨fun ht he => ⟨ht, he⟩, fun hk => hk⟩

private theorem cc_framesOk : CtrlClosed (·.FramesOK) :=
  ⟨.test, .bump⟩

private theorem decodePrefix_writes {see : Int} {p : Prog} (hp : p.Writes [.bInt .SEE]) :
    (BtiStep.decodePrefix see [] p).Writes [.bInt .SEE] := .setRegs (fun _ h => h) hp

private theorem decodePrefix_calls {see : Int} {cs : List CallKind} {p : Prog} (hp : p.Calls cs) :
    (BtiStep.decodePrefix see [] p).Calls cs := .setRegs hp

private theorem decodePrefix_choices {see : Int} {ks : List Nat} {p : Prog}
    (hp : p.ChoiceSites ks) : (BtiStep.decodePrefix see [] p).ChoiceSites ks := .setRegs hp

private theorem decodePrefix_noRaise {see : Int} {p : Prog} (hp : p.NoRaise) :
    (BtiStep.decodePrefix see [] p).NoRaise := .setRegs hp

private theorem decodePrefix_raises {see : Int} {rks : List RaiseKind} {p : Prog}
    (hp : p.Raises rks) : (BtiStep.decodePrefix see [] p).Raises rks := .setRegs hp

private theorem decodePrefix_drawsSafe {see : Int} {p : Prog} (hp : p.DrawsSafe) :
    (BtiStep.decodePrefix see [] p).DrawsSafe := hp

private theorem decodePrefix_framesOk {see : Int} {p : Prog} (hp : p.FramesOK) :
    (BtiStep.decodePrefix see [] p).FramesOK := .setRegs (seeFrames see) hp

private theorem eodW_writes {b : Bool} {ws : Footprint} {k : Prog} (hk : k.Writes ws) :
    (EodCases.eodW b k).Writes ws := by
  cases b with
  | false => exact hk
  | true => exact .test (.call fun _ => hk) hk

private theorem eodW_calls {b : Bool} {cs : List CallKind}
    (hbte : .branchTargetException ∈ cs) {k : Prog} (hk : k.Calls cs) :
    (EodCases.eodW b k).Calls cs := by
  cases b with
  | false => exact hk
  | true => exact .test (.call (fun _ => hbte) fun _ => hk) hk

private theorem eodW_choices {b : Bool} {ks : List Nat} {k : Prog} (hk : k.ChoiceSites ks) :
    (EodCases.eodW b k).ChoiceSites ks := by
  cases b with
  | false => exact hk
  | true => exact .test (.call fun _ => hk) hk

private theorem eodW_noRaise {b : Bool} {k : Prog} (hk : k.NoRaise) :
    (EodCases.eodW b k).NoRaise := by
  cases b with
  | false => exact hk
  | true => exact .test (.call fun _ => hk) hk

private theorem eodW_raises {b : Bool} {rks : List RaiseKind} {k : Prog} (hk : k.Raises rks) :
    (EodCases.eodW b k).Raises rks := by
  cases b with
  | false => exact hk
  | true => exact .test (.call fun _ => hk) hk

private theorem eodW_drawsSafe {b : Bool} {k : Prog} (hk : k.DrawsSafe) :
    (EodCases.eodW b k).DrawsSafe := by
  cases b with
  | false => exact hk
  | true => exact ⟨fun _ => hk, hk⟩

private theorem eodW_framesOk {b : Bool} {k : Prog} (hk : k.FramesOK) :
    (EodCases.eodW b k).FramesOK := by
  cases b with
  | false => exact hk
  | true => exact .test (.call fun _ => hk) hk

private theorem eodCases_all {F : Type} {D : Bool → F → Prog} {see : Int} {P : Prog → Prop}
    (h : ∀ b x, P (BtiStep.decodePrefix see [] (D b x))) :
    ∀ c ∈ EodCases.cases D see [], ∀ (real : Type) [Model.SailReal real] (x : F),
      P (c.prog real x) := by
  intro c hc real _ x
  simp only [EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h false x
  · exact h true x

private theorem eodCases_covers {F : Type} {f : Form} (D : Bool → F → Prog) (see : Int) :
    ∀ s : State, UserReady f s → ∃ c ∈ EodCases.cases D see [], c.ctx.Holds s.regs := by
  intro s _
  cases h : featureAt s.regs .FEAT_BTI
  · refine ⟨EodCases.caseB D see [] false, by simp [EodCases.cases], ?_⟩
    simp [EodCases.caseB, Ctx.Holds, Atom.holds, h]
  · refine ⟨EodCases.caseB D see [] true, by simp [EodCases.cases], ?_⟩
    simp [EodCases.caseB, Ctx.Holds, Atom.holds, h]

/-- Bundle of the 10 structural `FormValid` fields proved for every form in `Missing11`. -/
public structure StructuralValid {f : Form} (d : FormData f) : Prop where
  covers : ∀ s : State, UserReady f s → ∃ c ∈ d.cases, c.ctx.Holds s.regs
  lawful_fp : d.lawful = true → f.isFP = true
  writes_ok : d.AllProgs (·.Writes d.writes)
  calls_ok : d.AllProgs (·.Calls d.calls)
  choices_ok : d.AllProgs (·.ChoiceSites d.choices)
  raises_ok : d.raises = false → d.AllProgs (·.NoRaise)
  raiseKinds_ok : d.AllProgs (·.Raises d.raiseKinds)
  invisible_sub : ∀ i ∈ d.invisible, i ∈ d.choices
  drawsSafe_ok : d.AllProgs (·.DrawsSafe)
  framesOk : d.AllProgs (·.FramesOK)

private theorem dcps_valid (target : BitVec 2) {f : Form} {F : Type}
    (enc : F → BitVec 32) :
    StructuralValid (f := f)
      { Fields := F, encode := enc
        cases := EodCases.cases (fun b _ => debugChangeBody target b) f.seeIndex []
        reads := BtiStep.btiReads, lawful := false, writes := [.bInt .SEE]
        calls := [.branchTargetException, .debug], choices := [], raises := true
        raiseKinds := [.undefined], invisible := [] } where
  covers := eodCases_covers _ _
  lawful_fp h := by cases h
  writes_ok := eodCases_all fun _ _ => decodePrefix_writes
    (.test (eodW_writes (.call fun _ => .done)) (eodW_writes .raise))
  calls_ok := eodCases_all fun _ _ => decodePrefix_calls
    (.test (eodW_calls (by simp) (.call (fun _ => by simp [Call.kind]) fun _ => .done))
      (eodW_calls (by simp) .raise))
  choices_ok := eodCases_all fun _ _ => decodePrefix_choices
    (.test (eodW_choices (.call fun _ => .done)) (eodW_choices .raise))
  raises_ok h := by cases h
  raiseKinds_ok := eodCases_all fun _ _ => decodePrefix_raises
    (.test (eodW_raises (.call fun _ => .done))
      (eodW_raises (.raise fun _ => by simp [RaiseKind.of])))
  invisible_sub _ h := by cases h
  drawsSafe_ok := eodCases_all fun _ _ => decodePrefix_drawsSafe
    ⟨eodW_drawsSafe (fun _ => trivial), eodW_drawsSafe trivial⟩
  framesOk := eodCases_all fun _ _ => decodePrefix_framesOk
    (.test (eodW_framesOk (.call fun _ => .done)) (eodW_framesOk .raise))

private theorem timedWait_valid (interrupt : Bool) {f : Form} {F : Type}
    (enc : F → BitVec 32) (getRd : F → BitVec 5) :
    StructuralValid (f := f)
      { Fields := F, encode := enc
        cases := EodCases.cases (fun b x => .test (fun s => featureAt s.regs .FEAT_WFxT)
          (EodCases.eodW b (timedWaitProg interrupt (getRd x)))
          (EodCases.eodW b undefinedExit)) f.seeIndex []
        reads := timedWaitReads, lawful := false, writes := [.bInt .SEE]
        calls := [.branchTargetException, .timedWait], choices := [514], raises := true
        raiseKinds := [.undefined, .exceptionTaken], invisible := [] } where
  covers := eodCases_covers _ _
  lawful_fp h := by cases h
  writes_ok := eodCases_all fun _ _ => decodePrefix_writes (.test (eodW_writes
    (.peek fun _ => .test (.choose fun b => by
      cases b with
      | false => exact .call fun _ => .done
      | true => exact .raise)
      (.call fun _ => .done))) (eodW_writes .raise))
  calls_ok := eodCases_all fun _ _ => decodePrefix_calls (.test (eodW_calls (by simp)
    (.peek fun _ => .test (.choose fun b => by
      cases b with
      | false => exact .call (fun _ => by simp [Call.kind]) fun _ => .done
      | true => exact .raise)
      (.call (fun _ => by simp [Call.kind]) fun _ => .done))) (eodW_calls (by simp) .raise))
  choices_ok := eodCases_all fun _ _ => decodePrefix_choices (.test (eodW_choices
    (.peek fun _ => .test (.choose (by simp) fun b => by
      cases b with
      | false => exact .call fun _ => .done
      | true => exact .raise)
      (.call fun _ => .done))) (eodW_choices .raise))
  raises_ok h := by cases h
  raiseKinds_ok := eodCases_all fun _ _ => decodePrefix_raises (.test (eodW_raises
    (.peek fun _ => .test (.choose fun b => by
      cases b with
      | false => exact .call fun _ => .done
      | true => exact .raise fun _ => by simp [RaiseKind.of])
      (.call fun _ => .done))) (eodW_raises (.raise fun _ => by simp [RaiseKind.of])))
  invisible_sub _ h := by cases h
  drawsSafe_ok := eodCases_all fun _ _ => decodePrefix_drawsSafe ⟨eodW_drawsSafe
    (fun _ => ⟨⟨by simp [Undef.Safe], fun b => by
      cases b with
      | false => exact fun _ => trivial
      | true => exact trivial⟩,
      fun _ => trivial⟩), eodW_drawsSafe trivial⟩
  framesOk := eodCases_all fun _ _ => decodePrefix_framesOk (.test (eodW_framesOk
    (.peek fun _ => .test (.choose fun b => by
      cases b with
      | false => exact .call fun _ => .done
      | true => exact .raise)
      (.call fun _ => .done))) (eodW_framesOk .raise))

private theorem sysSeq_valid {f : Form} {F : Type} (enc : F → BitVec 32)
    (c1 c2 : F → Call Unit) (hc1 : ∀ x, (c1 x).kind = .sys) (hc2 : ∀ x, (c2 x).kind = .sys) :
    StructuralValid (f := f)
      { Fields := F, encode := enc
        cases := EodCases.cases (fun b x => EodCases.eodW b (sysSeq (c1 x) (c2 x))) f.seeIndex []
        reads := BtiStep.btiReads, lawful := false, writes := [.bInt .SEE]
        calls := [.branchTargetException, .sys], choices := [], raises := false
        raiseKinds := [], invisible := [] } where
  covers := eodCases_covers _ _
  lawful_fp h := by cases h
  writes_ok := eodCases_all fun _ _ => decodePrefix_writes
    (eodW_writes (.call fun _ => .call fun _ => .done))
  calls_ok := eodCases_all fun _ x => decodePrefix_calls
    (eodW_calls (by simp) (.call (fun _ => by simp [hc1]) fun _ =>
      .call (fun _ => by simp [hc2]) fun _ => .done))
  choices_ok := eodCases_all fun _ _ => decodePrefix_choices
    (eodW_choices (.call fun _ => .call fun _ => .done))
  raises_ok _ := eodCases_all fun _ _ => decodePrefix_noRaise
    (eodW_noRaise (.call fun _ => .call fun _ => .done))
  raiseKinds_ok := eodCases_all fun _ _ => decodePrefix_raises
    (eodW_raises (.call fun _ => .call fun _ => .done))
  invisible_sub _ h := by cases h
  drawsSafe_ok := eodCases_all fun _ _ => decodePrefix_drawsSafe
    (eodW_drawsSafe (fun _ _ => trivial))
  framesOk := eodCases_all fun _ _ => decodePrefix_framesOk
    (eodW_framesOk (.call fun _ => .call fun _ => .done))

public section

theorem Dcps1.structural_ok : StructuralValid Dcps1.data := dcps_valid 1#2 Dcps1.encode
theorem Dcps2.structural_ok : StructuralValid Dcps2.data := dcps_valid 2#2 Dcps2.encode
theorem Dcps3.structural_ok : StructuralValid Dcps3.data := dcps_valid 3#2 Dcps3.encode
theorem Wfet.structural_ok : StructuralValid Wfet.data := timedWait_valid false Wfet.encode (·.rd)
theorem Wfit.structural_ok : StructuralValid Wfit.data := timedWait_valid true Wfit.encode (·.rd)

theorem Sys.structural_ok : StructuralValid Sys.data :=
  sysSeq_valid Sys.encode _ _ (fun _ => rfl) (fun _ => rfl)
theorem Sysl.structural_ok : StructuralValid Sysl.data :=
  sysSeq_valid Sysl.encode _ _ (fun _ => rfl) (fun _ => rfl)
theorem Mrs.structural_ok : StructuralValid Mrs.data :=
  sysSeq_valid Mrs.encode _ _ (fun _ => rfl) (fun _ => rfl)
theorem Msr.structural_ok : StructuralValid Msr.data :=
  sysSeq_valid Msr.encode _ _ (fun _ => rfl) (fun _ => rfl)

theorem Sysp.structural_ok : StructuralValid Sysp.data where
  covers := eodCases_covers _ _
  lawful_fp h := by cases h
  writes_ok := eodCases_all fun _ x => decodePrefix_writes (.test (eodW_writes (by
    split
    · exact .raise
    · exact .call fun _ => .call fun _ => .done)) (eodW_writes .raise))
  calls_ok := eodCases_all fun _ x => decodePrefix_calls (.test (eodW_calls (by decide) (by
    split
    · exact .raise
    · exact .call (fun _ => by simp [Call.kind]; decide) fun _ =>
        .call (fun _ => by simp [Call.kind]; decide) fun _ => .done))
    (eodW_calls (by decide) .raise))
  choices_ok := eodCases_all fun _ x => decodePrefix_choices (.test (eodW_choices (by
    split
    · exact .raise
    · exact .call fun _ => .call fun _ => .done)) (eodW_choices .raise))
  raises_ok h := by cases h
  raiseKinds_ok := eodCases_all fun _ x => decodePrefix_raises (.test (eodW_raises (by
    split
    · exact .raise fun _ => by simp [RaiseKind.of]; decide
    · exact .call fun _ => .call fun _ => .done))
    (eodW_raises (.raise fun _ => by simp [RaiseKind.of]; decide)))
  invisible_sub _ h := by cases h
  drawsSafe_ok := eodCases_all fun _ x => decodePrefix_drawsSafe ⟨eodW_drawsSafe (by
    split
    · exact trivial
    · exact fun _ _ => trivial), eodW_drawsSafe trivial⟩
  framesOk := eodCases_all fun _ x => decodePrefix_framesOk (.test (eodW_framesOk (by
    split
    · exact .raise
    · exact .call fun _ => .call fun _ => .done)) (eodW_framesOk .raise))

private theorem daif_writes (field : Model.PSTATEField) (crm : BitVec 4) :
    (MsrImmediate.daif field crm).Writes [.bInt .SEE] := by
  unfold MsrImmediate.daif
  have htrap : (MsrImmediate.daifTrap field crm).Writes [.bInt .SEE] := by
    unfold MsrImmediate.daifTrap
    refine askEL2_closed (cc_writes _) fun b => ?_
    cases b with
    | false => exact .call fun _ => .call fun _ => .done
    | true =>
      exact .test (.call fun _ => .call fun _ => .done) (.call fun _ => .call fun _ => .done)
  refine askHost_closed (cc_writes _) fun b => ?_
  cases b with
  | false => exact .test htrap (.call fun _ => .done)
  | true => exact htrap

private theorem daif_calls (field : Model.PSTATEField) (crm : BitVec 4) :
    (MsrImmediate.daif field crm).Calls [.branchTargetException, .sys, .systemAccessTrap] := by
  unfold MsrImmediate.daif
  have hwp : (MsrImmediate.writePState field crm).Calls
      [.branchTargetException, .sys, .systemAccessTrap] :=
    .call (fun _ => by simp [Call.kind]) fun _ => .done
  have htrap : (MsrImmediate.daifTrap field crm).Calls
      [.branchTargetException, .sys, .systemAccessTrap] := by
    unfold MsrImmediate.daifTrap
    refine askEL2_closed (cc_calls _) fun b => ?_
    cases b with
    | false => exact .call (fun _ => by decide) fun _ => hwp
    | true =>
      exact .test (.call (fun _ => by decide) fun _ => hwp)
        (.call (fun _ => by decide) fun _ => hwp)
  refine askHost_closed (cc_calls _) fun b => ?_
  cases b with
  | false => exact .test htrap hwp
  | true => exact htrap

private theorem daif_choices (field : Model.PSTATEField) (crm : BitVec 4) :
    (MsrImmediate.daif field crm).ChoiceSites [] := by
  unfold MsrImmediate.daif
  have htrap : (MsrImmediate.daifTrap field crm).ChoiceSites [] := by
    unfold MsrImmediate.daifTrap
    refine askEL2_closed (cc_choices _) fun b => ?_
    cases b with
    | false => exact .call fun _ => .call fun _ => .done
    | true =>
      exact .test (.call fun _ => .call fun _ => .done) (.call fun _ => .call fun _ => .done)
  refine askHost_closed (cc_choices _) fun b => ?_
  cases b with
  | false => exact .test htrap (.call fun _ => .done)
  | true => exact htrap

private theorem daif_raises (field : Model.PSTATEField) (crm : BitVec 4) :
    (MsrImmediate.daif field crm).Raises [.undefined, .see] := by
  unfold MsrImmediate.daif
  have htrap : (MsrImmediate.daifTrap field crm).Raises [.undefined, .see] := by
    unfold MsrImmediate.daifTrap
    refine askEL2_closed (cc_raises _) fun b => ?_
    cases b with
    | false => exact .call fun _ => .call fun _ => .done
    | true =>
      exact .test (.call fun _ => .call fun _ => .done) (.call fun _ => .call fun _ => .done)
  refine askHost_closed (cc_raises _) fun b => ?_
  cases b with
  | false => exact .test htrap (.call fun _ => .done)
  | true => exact htrap

private theorem daif_drawsSafe (field : Model.PSTATEField) (crm : BitVec 4) :
    (MsrImmediate.daif field crm).DrawsSafe := by
  unfold MsrImmediate.daif
  have htrap : (MsrImmediate.daifTrap field crm).DrawsSafe := by
    unfold MsrImmediate.daifTrap
    refine askEL2_closed cc_drawsSafe fun b => ?_
    cases b with
    | false => exact fun _ _ => trivial
    | true => exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  refine askHost_closed cc_drawsSafe fun b => ?_
  cases b with
  | false => exact ⟨htrap, fun _ => trivial⟩
  | true => exact htrap

private theorem daif_framesOk (field : Model.PSTATEField) (crm : BitVec 4) :
    (MsrImmediate.daif field crm).FramesOK := by
  unfold MsrImmediate.daif
  have htrap : (MsrImmediate.daifTrap field crm).FramesOK := by
    unfold MsrImmediate.daifTrap
    refine askEL2_closed cc_framesOk fun b => ?_
    cases b with
    | false => exact .call fun _ => .call fun _ => .done
    | true =>
      exact .test (.call fun _ => .call fun _ => .done) (.call fun _ => .call fun _ => .done)
  refine askHost_closed cc_framesOk fun b => ?_
  cases b with
  | false => exact .test htrap (.call fun _ => .done)
  | true => exact htrap

theorem MsrImmediate.structural_ok : StructuralValid MsrImmediate.data where
  covers := eodCases_covers _ _
  lawful_fp h := by cases h
  writes_ok := eodCases_all fun _ x => decodePrefix_writes (by
    unfold MsrImmediate.body
    cases MsrImmediate.routingError x
    · refine eodW_writes (.call fun _ => .bump ?_)
      split
      · refine .bump ?_
        unfold MsrImmediate.selected
        split
        · exact .test (.call fun _ => .done) .raise
        · exact .test (.call fun _ => .done) .raise
        · split
          · exact .test (.call fun _ => .done) .raise
          · split
            · exact .test (.call fun _ => .done) .raise
            · split
              · exact .test (.call fun _ => .done) .raise
              · exact .raise
        · exact .test (.call fun _ => .done) .raise
        · exact daif_writes _ _
        · exact daif_writes _ _
        · exact .raise
      · exact .raise
    · exact .raise)
  calls_ok := eodCases_all fun _ x => decodePrefix_calls (by
    unfold MsrImmediate.body
    cases MsrImmediate.routingError x
    · refine eodW_calls (by decide)
        (.call (fun _ => by simp [Call.kind]; decide) fun _ => .bump ?_)
      split
      · refine .bump ?_
        unfold MsrImmediate.selected
        split
        · exact .test (.call (fun _ => by simp [Call.kind]; decide) fun _ => .done) .raise
        · exact .test (.call (fun _ => by simp [Call.kind]; decide) fun _ => .done) .raise
        · split
          · exact .test (.call (fun _ => by simp [Call.kind]; decide) fun _ => .done) .raise
          · split
            · exact .test (.call (fun _ => by simp [Call.kind]; decide) fun _ => .done) .raise
            · split
              · exact .test (.call (fun _ => by simp [Call.kind]; decide) fun _ => .done) .raise
              · exact .raise
        · exact .test (.call (fun _ => by simp [Call.kind]; decide) fun _ => .done) .raise
        · exact daif_calls _ _
        · exact daif_calls _ _
        · exact .raise
      · exact .raise
    · exact .raise)
  choices_ok := eodCases_all fun _ x => decodePrefix_choices (by
    unfold MsrImmediate.body
    cases MsrImmediate.routingError x
    · refine eodW_choices (.call fun _ => .bump ?_)
      split
      · refine .bump ?_
        unfold MsrImmediate.selected
        split
        · exact .test (.call fun _ => .done) .raise
        · exact .test (.call fun _ => .done) .raise
        · split
          · exact .test (.call fun _ => .done) .raise
          · split
            · exact .test (.call fun _ => .done) .raise
            · split
              · exact .test (.call fun _ => .done) .raise
              · exact .raise
        · exact .test (.call fun _ => .done) .raise
        · exact daif_choices _ _
        · exact daif_choices _ _
        · exact .raise
      · exact .raise
    · exact .raise)
  raises_ok h := by cases h
  raiseKinds_ok := eodCases_all fun _ x => decodePrefix_raises (by
    unfold MsrImmediate.body
    cases MsrImmediate.routingError x
    · refine eodW_raises (.call fun _ => .bump ?_)
      split
      · refine .bump ?_
        unfold MsrImmediate.selected
        split
        · exact .test (.call fun _ => .done) (.raise fun _ => by simp [RaiseKind.of]; decide)
        · exact .test (.call fun _ => .done) (.raise fun _ => by simp [RaiseKind.of]; decide)
        · split
          · exact .test (.call fun _ => .done) (.raise fun _ => by simp [RaiseKind.of]; decide)
          · split
            · exact .test (.call fun _ => .done) (.raise fun _ => by simp [RaiseKind.of]; decide)
            · split
              · exact .test (.call fun _ => .done) (.raise fun _ => by simp [RaiseKind.of]; decide)
              · exact .raise fun _ => by simp [RaiseKind.of]; decide
        · exact .test (.call fun _ => .done) (.raise fun _ => by simp [RaiseKind.of]; decide)
        · exact daif_raises _ _
        · exact daif_raises _ _
        · exact .raise fun _ => by simp [RaiseKind.of]; decide
      · exact .raise fun _ => by simp [RaiseKind.of]; decide
    · exact .raise fun _ => by simp [RaiseKind.of]; decide)
  invisible_sub _ h := by cases h
  drawsSafe_ok := eodCases_all fun _ x => decodePrefix_drawsSafe (by
    unfold MsrImmediate.body
    cases MsrImmediate.routingError x
    · refine eodW_drawsSafe (fun _ => ?_)
      unfold MsrImmediate.continuation
      split
      · unfold MsrImmediate.selected
        split
        · exact ⟨fun _ => trivial, trivial⟩
        · exact ⟨fun _ => trivial, trivial⟩
        · split
          · exact ⟨fun _ => trivial, trivial⟩
          · split
            · exact ⟨fun _ => trivial, trivial⟩
            · split
              · exact ⟨fun _ => trivial, trivial⟩
              · exact trivial
        · exact ⟨fun _ => trivial, trivial⟩
        · exact daif_drawsSafe _ _
        · exact daif_drawsSafe _ _
        · exact trivial
      · exact trivial
    · exact trivial)
  framesOk := eodCases_all fun _ x => decodePrefix_framesOk (by
    unfold MsrImmediate.body
    cases MsrImmediate.routingError x
    · refine eodW_framesOk (.call fun _ => .bump ?_)
      split
      · refine .bump ?_
        unfold MsrImmediate.selected
        split
        · exact .test (.call fun _ => .done) .raise
        · exact .test (.call fun _ => .done) .raise
        · split
          · exact .test (.call fun _ => .done) .raise
          · split
            · exact .test (.call fun _ => .done) .raise
            · split
              · exact .test (.call fun _ => .done) .raise
              · exact .raise
        · exact .test (.call fun _ => .done) .raise
        · exact daif_framesOk _ _
        · exact daif_framesOk _ _
        · exact .raise
      · exact .raise
    · exact .raise)

end

end IsaWitness.Forms.System.Missing11
