/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.HintWaitLiveness
public import IsaWitness.Chip.GB10.PacVheWalk
import IsaWitness.Chip.GB10.PacExceptionLiveness
import all IsaWitness.Chip.GB10.PacHintArithmetic
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PacSigningControl
import all IsaWitness.Std.UserView.Decode.Forms.Internal.HintAliasRetry
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

import IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.Kit.ReadyBtiStep
import IsaWitness.Std.Arch.SysTableRows
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section

/-! The actual HINT aliases on the signed GB10 VHE profile. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Forms.System IsaWitness.Std.Exception
open IsaWitness.Chip IsaWitness.Chip.GB10


namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

private theorem eodBind_noME (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (taken : TakenBtiEdge s) (a : SailM Unit) (body : NoME a s ∧ NoSee (a s)) :
    NoME (__ArmCertEndOfDecode () >>= fun _ => a) s ∧ NoSee ((__ArmCertEndOfDecode () >>= fun _ => a) s) := by
  apply sailBind_noME_noSee
  · cases en : featureAt s.regs .FEAT_BTI
    · exact ⟨noME_of_ok (eod_off s en), by rw [eod_off s en]; trivial⟩
    · have eod := eod_on_btc s en cfg.aarch64 cfg.aa64el0
      have check := btc_run s en cfg.aarch64 cfg.aa64el0
      cases fault : btiFault s
      · have ran : __ArmCertEndOfDecode () s = .ok () s := by
          simp only [eod, check, fault, Bool.false_eq_true, ↓reduceIte]
        exact ⟨noME_of_ok ran, by rw [ran]; trivial⟩
      · obtain ⟨e, t, checked, clean⟩ := (takenBtiEdge_iff s).1 taken en fault
        have ran : __ArmCertEndOfDecode () s = .error (.User e) t := by
          simp only [eod, check, fault, ↓reduceIte, bteAt_run, checked]
        refine ⟨noME_iff.2 ?_, by rw [ran]; exact clean⟩
        intro err u h
        rw [ran] at h
        cases h
        exact ⟨_, rfl⟩
  · intro _ t h
    have same : t = s := by
      cases enabled : featureAt s.regs .FEAT_BTI
      · rw [eod_off s enabled] at h
        exact (EStateM.Result.ok.inj h).2.symm
      · have eod := eod_on_btc s enabled cfg.aarch64 cfg.aa64el0
        have check := btc_run s enabled cfg.aarch64 cfg.aa64el0
        cases fault : btiFault s
        · simp only [eod, check, fault, Bool.false_eq_true, ↓reduceIte] at h
          exact (EStateM.Result.ok.inj h).2.symm
        · obtain ⟨e, cut, observed, _⟩ := (takenBtiEdge_iff s).1 taken enabled fault
          simp only [eod, check, fault, ↓reduceIte, bteAt_run, observed] at h
          contradiction
    exact same.symm ▸ body

private theorem pacSpCompatible_runs (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ∃ flag t, BTypeCompatible_PACIXSP () s = .ok flag t ∧ t.regs = s.regs := by
  let a := bumpState 1346 s
  obtain ⟨val, draw⟩ : ∃ i, undefined_int_at (nextLabel 1346 s) () a = .ok i a := ⟨_, rfl⟩
  have aDef : bumpState 1346 s = a := rfl
  have rd : (Register.PSTATE.get a.regs).EL = EL0 := cfg.el0
  have sctlr := LdstKit.sctlr1_run a cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have stable : (bumpState 667 (skipState (LdstKit.regime0Sites a.regs) a)).regs = s.regs :=
    skipState_regs _ _
  cases first : ((Register.PSTATE.get a.regs).BTYPE == 1#2) <;>
    cases second : ((Register.PSTATE.get a.regs).BTYPE == 2#2) <;>
    cases third : ((Register.PSTATE.get a.regs).BTYPE == 3#2) <;>
    simp only [BTypeCompatible_PACIXSP, Bind.bind, EStateM.bind, occLabel_run, aDef, draw,
      PreSail.readReg_apply, rd, first, second, third, sctlr, pure, EStateM.pure,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  all_goals first | exact ⟨_, _, rfl, rfl⟩ | exact ⟨_, _, rfl, stable⟩

private def pacInstruction (keyA : Bool) (d n : BitVec 5) (sp : Bool) : SailM Unit :=
  if keyA then execute_aarch64_instrs_integer_pac_pacia_dp_1src d.toNat n.toNat sp
  else execute_aarch64_instrs_integer_pac_pacib_dp_1src d.toNat n.toNat sp

private theorem pacInstruction_noME (keyA : Bool) (d n : BitVec 5) (sp : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (compute : ∀ x y, NoME (pacEL0Key keyA x y) s ∧ NoSee (pacEL0Key keyA x y s)) :
    NoME (pacInstruction keyA d n sp) s ∧ NoSee (pacInstruction keyA d n sp s) := by
  let x := if d.toNat = 31 then 0#64 else s.regs.gpr[d.toNat]?.getD 0
  let ordinary := if n.toNat = 31 then 0#64 else s.regs.gpr[n.toNat]?.getD 0
  let y := if sp then s.regs.SP_EL0 else ordinary
  have rdD : X_read d.toNat 64 s = .ok x s := by
    have h := Regs.x_read64_total_spec d.toNat s d.isLt
    exact h
  have rdN : X_read n.toNat 64 s = .ok ordinary s := by
    have h := Regs.x_read64_total_spec n.toNat s n.isLt
    exact h
  have rdSp := Regs.sp_read_el0 s cfg.el0
  have after := sailBind_noME_noSee (pacEL0Key keyA x y) (fun value => X_set d.toNat 64 value) s
    (compute x y) (fun v t _ =>
      let out := SysTable.xSetSpec d v t
      ⟨noME_of_ok out, by rw [out]; trivial⟩)
  cases present : featureAt s.regs .FEAT_PAuth
  · exact outcomes_of_eq (by cases keyA <;>
      simp only [pacInstruction, execute_aarch64_instrs_integer_pac_pacia_dp_1src,
        execute_aarch64_instrs_integer_pac_pacib_dp_1src, HavePACExt, feature_run,
        present, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind]) ⟨noME_pure () s, trivial⟩
  · refine outcomes_of_eq ?_ after
    cases keyA <;> cases sp <;>
      simp only [pacInstruction, pacEL0Key, execute_aarch64_instrs_integer_pac_pacia_dp_1src,
        execute_aarch64_instrs_integer_pac_pacib_dp_1src, HavePACExt, feature_run, present,
        rdD, rdN, rdSp, y, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind]


/-- The PACIXSP path writes only the compatibility flag before EOD. -/
private def pacSpReady (before after : State) : Prop :=
  after.regs = before.regs ∨ ∃ bit, after.regs = Register.BTypeCompatible.set bit before.regs

private def pacSpDecode (keyA : Bool) : SailM Unit :=
  if keyA then decode_pacia_aarch64_instrs_integer_pac_pacia_hint 1#3 3#4
  else decode_pacib_aarch64_instrs_integer_pac_pacib_hint 3#3 3#4

private theorem pacSpDecode_noME (keyA : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (taken : ∀ t, pacSpReady s t → TakenBtiEdge t)
    (compute : ∀ t, pacSpReady s t → ∀ x y,
      NoME (pacEL0Key keyA x y) t ∧ NoSee (pacEL0Key keyA x y t)) :
    NoME (pacSpDecode keyA) s ∧ NoSee (pacSpDecode keyA s) := by
  let tailRun (t : State) := (__ArmCertEndOfDecode () >>= fun _ => pacInstruction keyA 30#5 0#5 true) t
  have tail (t : State) (reached : pacSpReady s t) :
      NoME (__ArmCertEndOfDecode () >>= fun _ => pacInstruction keyA 30#5 0#5 true) t ∧ NoSee (tailRun t) := by
    have configuration : ReadyBtiStep.ExecutionConfig t.regs := by
      rcases reached with same | ⟨bit, set⟩
      · exact same.symm ▸ cfg
      · rw [set]
        obtain ⟨a,b,c,d,e⟩ := cfg
        exact ⟨a,b,c,d,e⟩
    exact eodBind_noME t configuration (taken t reached) _
      (pacInstruction_noME keyA 30#5 0#5 true t configuration (compute t reached))
  have aWord : BitVec.setWidth 7 (3#4 +++ 1#3) = 25#7 := rfl
  have bWord : BitVec.setWidth 7 (3#4 +++ 3#3) = 27#7 := rfl
  cases bti : featureAt s.regs .FEAT_BTI
  · have same : pacSpDecode keyA s = tailRun s := by
      cases keyA <;>
        simp only [pacSpDecode, decode_pacia_aarch64_instrs_integer_pac_pacia_hint,
          decode_pacib_aarch64_instrs_integer_pac_pacib_hint, tailRun, pacInstruction, HaveBTIExt,
          feature_run, bti, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure,
          aWord, bWord, ArmFull.assert, PreSail.assert] <;> rfl
    exact outcomes_of_eq same (tail s (Or.inl rfl))
  · obtain ⟨flag, t, compat, stable⟩ := pacSpCompatible_runs s cfg
    let after := {t with regs := Register.BTypeCompatible.set flag t.regs}
    have set : SetBTypeCompatible flag t = .ok () after := rfl
    have same : pacSpDecode keyA s = tailRun after := by
      cases keyA <;>
        simp only [pacSpDecode, decode_pacia_aarch64_instrs_integer_pac_pacia_hint,
          decode_pacib_aarch64_instrs_integer_pac_pacib_hint, tailRun, pacInstruction, HaveBTIExt,
          feature_run, bti, compat, set, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure,
          aWord, bWord, ArmFull.assert, PreSail.assert] <;> rfl
    exact outcomes_of_eq same (tail after (Or.inr ⟨flag, congrArg (Register.BTypeCompatible.set flag) stable⟩))

private theorem xpaclriDecode_noME (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (taken : TakenBtiEdge s)
    (strip : NoME (execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false) s ∧
      NoSee (execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false s)) :
    NoME (decode_xpac_aarch64_instrs_integer_pac_strip_hint ()) s := by
  exact (eodBind_noME s cfg taken _ strip).1

private theorem pac1716Decode_noME (keyA : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (taken : TakenBtiEdge s)
    (compute : ∀ x y, NoME (pacEL0Key keyA x y) s ∧ NoSee (pacEL0Key keyA x y s)) :
    NoME (if keyA then decode_pacia_aarch64_instrs_integer_pac_pacia_hint 0#3 1#4
      else decode_pacib_aarch64_instrs_integer_pac_pacib_hint 2#3 1#4) s := by
  have out := (eodBind_noME s cfg taken _ (pacInstruction_noME keyA 17#5 16#5 false s cfg compute)).1
  cases keyA <;> exact out

private theorem pacZDecode_noME (keyA : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (taken : TakenBtiEdge s)
    (compute : ∀ x y, NoME (pacEL0Key keyA x y) s ∧ NoSee (pacEL0Key keyA x y s)) :
    NoME (if keyA then decode_pacia_aarch64_instrs_integer_pac_pacia_hint 0#3 3#4
      else decode_pacib_aarch64_instrs_integer_pac_pacib_hint 2#3 3#4) s := by
  have out := (eodBind_noME s cfg taken _ (pacInstruction_noME keyA 30#5 31#5 false s cfg compute)).1
  cases keyA <;> exact out

private theorem hintKind_see_fields (crm : BitVec 4) (op2 : BitVec 3) (name : String)
    (selected : Hint.kind crm op2 = .see name) :
    (crm = 0#4 ∧ op2 = 7#3) ∨ (crm = 1#4 ∧ op2 = 0#3) ∨ (crm = 1#4 ∧ op2 = 2#3) ∨
    (crm = 3#4 ∧ op2 = 0#3) ∨ (crm = 3#4 ∧ op2 = 1#3) ∨ (crm = 3#4 ∧ op2 = 2#3) ∨
    (crm = 3#4 ∧ op2 = 3#3) := by
  unfold Hint.kind at selected
  split at selected <;> try contradiction
  all_goals first
    | exact Or.inl ⟨BitVec.eq_of_toNat_eq ‹_›, BitVec.eq_of_toNat_eq ‹_›⟩
    | exact Or.inr (Or.inl ⟨BitVec.eq_of_toNat_eq ‹_›, BitVec.eq_of_toNat_eq ‹_›⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨BitVec.eq_of_toNat_eq ‹_›, BitVec.eq_of_toNat_eq ‹_›⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨BitVec.eq_of_toNat_eq ‹_›, BitVec.eq_of_toNat_eq ‹_›⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨BitVec.eq_of_toNat_eq ‹_›, BitVec.eq_of_toNat_eq ‹_›⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨BitVec.eq_of_toNat_eq ‹_›, BitVec.eq_of_toNat_eq ‹_›⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨BitVec.eq_of_toNat_eq ‹_›, BitVec.eq_of_toNat_eq ‹_›⟩)))))


private structure HintPacContext (s : State) : Prop where
  config : ReadyBtiStep.ExecutionConfig s.regs
  user : Debug.UserCtx s
  live : haltedAt s.regs = false
  quiet : CatchQuiet s
  encoding : ThisInstrA64 s.regs
  shape : VheWitnessShape s
  t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)
  nonSecure : NonSecureCycle s.regs

private theorem hintPacContext_regs {s t : State} (same : t.regs = s.regs)
    (ctx : HintPacContext s) : HintPacContext t := by
  refine ⟨same.symm ▸ ctx.config, userCtx_congr ctx.user same,
    same.symm ▸ ctx.live, ?_, same.symm ▸ ctx.encoding, ?_, same.symm ▸ ctx.t1sz, same.symm ▸ ctx.nonSecure⟩
  · unfold CatchQuiet at *
    rw [same]
    exact ctx.quiet
  · obtain ⟨chip, hcr, tcr, ctl, mair, scr⟩ := ctx.shape
    exact ⟨same.symm ▸ chip, same.symm ▸ hcr, same.symm ▸ tcr,
      same.symm ▸ ctl, same.symm ▸ mair, same.symm ▸ scr⟩

private theorem hintPacContext_setSEE (s : State) (ctx : HintPacContext s) (see : Int) :
    HintPacContext {s with regs := Register.SEE.set see s.regs} := by
  obtain ⟨cfg, usr, live, quiet, enc, ⟨matched, hcr, tcr, ctl, mair, scr⟩, t1sz, ns⟩ := ctx
  obtain ⟨u0,u64,upper,sec,lower,pmu⟩ := usr
  obtain ⟨k0,k64,kExt,kUpper,kImp⟩ := cfg
  obtain ⟨i, ⟨midr,revidr,features⟩, limits, ⟨pa,counters,dbg,zero⟩⟩ := matched
  have oldEncoding := thisInstrA64_iff.mp enc
  have afterEncoding : ThisInstrA64 (Register.SEE.set see s.regs) := thisInstrA64_iff.mpr oldEncoding
  exact ⟨⟨k0,k64,kExt,kUpper,kImp⟩, ⟨u0,u64,upper,sec,lower,pmu⟩, live, quiet, afterEncoding,
    ⟨⟨i, ⟨midr,revidr,features⟩, limits, ⟨pa,counters,dbg,zero⟩⟩,hcr,tcr,ctl,mair,scr⟩, t1sz, ns⟩

private theorem hintPacContext_setBTypeCompatible (s : State) (ctx : HintPacContext s) (flag : Bool) :
    HintPacContext {s with regs := Register.BTypeCompatible.set flag s.regs} := by
  obtain ⟨cfg, usr, live, quiet, enc, ⟨matched, hcr, tcr, ctl, mair, scr⟩, t1sz, ns⟩ := ctx
  obtain ⟨u0,u64,upper,sec,lower,pmu⟩ := usr
  obtain ⟨k0,k64,kExt,kUpper,kImp⟩ := cfg
  obtain ⟨i, ⟨midr,revidr,features⟩, limits, ⟨pa,counters,dbg,zero⟩⟩ := matched
  have oldEncoding := thisInstrA64_iff.mp enc
  have afterEncoding : ThisInstrA64 (Register.BTypeCompatible.set flag s.regs) := thisInstrA64_iff.mpr oldEncoding
  exact ⟨⟨k0,k64,kExt,kUpper,kImp⟩, ⟨u0,u64,upper,sec,lower,pmu⟩, live, quiet, afterEncoding,
    ⟨⟨i, ⟨midr,revidr,features⟩, limits, ⟨pa,counters,dbg,zero⟩⟩,hcr,tcr,ctl,mair,scr⟩, t1sz, ns⟩

private theorem hintPacContext_sp {s t : State} (ctx : HintPacContext s) (ready : pacSpReady s t) :
    HintPacContext t := by
  rcases ready with same | ⟨bit,same⟩
  · exact hintPacContext_regs same ctx
  · exact hintPacContext_regs same (hintPacContext_setBTypeCompatible s ctx bit)

private theorem hintPac_bti {s : State} (ctx : HintPacContext s) : TakenBtiEdge s := by
  apply (takenBtiEdge_iff s).2
  intro _ _
  obtain ⟨t, took⟩ := gb10_branchTargetException_taken (pcBits s) s
    ctx.user ctx.live ctx.quiet ctx.encoding ctx.shape.hardware.full
  exact ⟨_, t, took, rfl⟩

private theorem hintPac_bottom {s : State} (ctx : HintPacContext s) : RegsBottom48 s.regs := by
  intro top t same
  have ready := hintPacContext_regs same ctx
  obtain ⟨u, ran, stable⟩ := gb10_bottomPACBit_48 top t ready.user ready.shape ready.t1sz ready.nonSecure
  exact ⟨u, ran, stable.trans same⟩

private theorem hintPac_sign (keyA : Bool) {s : State} (ctx : HintPacContext s) (x y : BitVec 64) :
    NoME (pacEL0Key keyA x y) s ∧ NoSee (pacEL0Key keyA x y s) := by
  change NoME (pacEL0Key keyA x y) s ∧ NoSee (pacEL0Key keyA x y s)
  refine pacEL0Key_noME keyA x y s ctx.config (vheHostAt ctx.shape) ctx.live ?_ ?_
  · intro key t same
    have ready := hintPacContext_regs same ctx
    have host := vheHostAt ready.shape
    have regime : RegsVheRegime t.regs := by
      intro u stable
      have uCtx := hintPacContext_regs stable ready
      obtain ⟨v, ran, regs⟩ := gb10_translationRegime_vhe u uCtx.user uCtx.nonSecure
        (vheHostAt uCtx.shape)
      exact ⟨v, ran, regs.trans stable⟩
    have matched := matchesChip_of_full ready.shape.hardware.full
    exact addPACInstr_returns x y key t ready.config host regime (hintPac_bottom ready)
      (featureAt_of_commonFeature matched (by decide)) (featureAt_of_commonFeature matched (by decide))
      (featureAt_of_commonFeature matched (by decide)) (featureAt_of_commonFeature matched (by decide))
      (featureAt_of_commonFeature matched (by decide))
  · intro t same enabled
    have ready := hintPacContext_regs same ctx
    exact gb10_pacTrap_taken EL3 t ready.user ready.live ready.quiet ready.encoding
      ready.shape.hardware.full (by decide) enabled (fun eq => by contradiction)

private theorem hintPac_retry {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ctx : HintPacContext s) (name : String) (selected : Hint.kind x.CRm x.op2 = .see name) :
    NoME (ExecuteA64 (real := real) (Hint.encode x)) (hintRetryState s) := by
  let t := hintRetryState s
  have cfg : HintPacContext t := by
    change HintPacContext (hintRetryState s)
    rw [hintRetryState_eq]
    let base := {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
    exact hintPacContext_regs (s := base) (t := bumpState 4018 base) rfl
      (hintPacContext_setSEE s ctx Hint.form.seeIndex)
  have covers := hintKind_see_fields x.CRm x.op2 name selected
  have sign (keyA : Bool) (see : Int) :
      ∀ a b, NoME (pacEL0Key keyA a b) {t with regs := Register.SEE.set see t.regs} ∧
        NoSee (pacEL0Key keyA a b {t with regs := Register.SEE.set see t.regs}) :=
    hintPac_sign keyA (hintPacContext_setSEE t cfg see)
  have represent (crm : BitVec 4) (op : BitVec 3) (hcrm : x.CRm = crm) (hop : x.op2 = op) :
      Hint.encode x = Hint.raw crm op := by simp only [Hint.encode, hcrm, hop]
  rcases covers with hp | hp | hp | hp | hp | hp | hp
  · have route := congrFun (show ExecuteA64 (real := real) (Hint.raw 0#4 7#3) =
        ExecuteA64 (real := real) (Hint.raw 0#4 7#3) from rfl) t
    clear route
    rw [represent 0#4 7#3 hp.1 hp.2]
    have edge := retry_xpaclri (real := real) s ctx.live
    let u := {t with regs := Register.SEE.set 1033 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 1033
    have checked := xpaclriDecode_noME u next.config (hintPac_bti next)
      (stripHintExecute_noME u next.config (hintPac_bottom next))
    apply noME_iff.2
    intro error final failed
    exact (noME_iff.1 checked) error final (edge.symm.trans failed)
  · have route := congrFun (show ExecuteA64 (real := real) (Hint.raw 1#4 0#3) =
        ExecuteA64 (real := real) (Hint.raw 1#4 0#3) from rfl) t
    clear route
    rw [represent 1#4 0#3 hp.1 hp.2]
    have edge := retry_pacia1716 (real := real) s ctx.live
    let u := {t with regs := Register.SEE.set 712 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 712
    have checked := pac1716Decode_noME true u next.config (hintPac_bti next) (sign true 712)
    apply noME_iff.2
    intro error final failed
    exact (noME_iff.1 checked) error final (edge.symm.trans failed)
  · have route := congrFun (show ExecuteA64 (real := real) (Hint.raw 1#4 2#3) =
        ExecuteA64 (real := real) (Hint.raw 1#4 2#3) from rfl) t
    clear route
    rw [represent 1#4 2#3 hp.1 hp.2]
    have edge := retry_pacib1716 (real := real) s ctx.live
    let u := {t with regs := Register.SEE.set 714 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 714
    have checked := pac1716Decode_noME false u next.config (hintPac_bti next) (sign false 714)
    apply noME_iff.2
    intro error final failed
    exact (noME_iff.1 checked) error final (edge.symm.trans failed)
  · have route := congrFun (show ExecuteA64 (real := real) (Hint.raw 3#4 0#3) =
        ExecuteA64 (real := real) (Hint.raw 3#4 0#3) from rfl) t
    clear route
    rw [represent 3#4 0#3 hp.1 hp.2]
    have edge := retry_paciaz (real := real) s ctx.live
    let u := {t with regs := Register.SEE.set 712 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 712
    have checked := pacZDecode_noME true u next.config (hintPac_bti next) (sign true 712)
    apply noME_iff.2
    intro error final failed
    exact (noME_iff.1 checked) error final (edge.symm.trans failed)
  · have route := congrFun (show ExecuteA64 (real := real) (Hint.raw 3#4 1#3) =
        ExecuteA64 (real := real) (Hint.raw 3#4 1#3) from rfl) t
    clear route
    rw [represent 3#4 1#3 hp.1 hp.2]
    have edge := retry_paciasp (real := real) s ctx.live
    let u := {t with regs := Register.SEE.set 712 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 712
    have checked := (pacSpDecode_noME true u next.config
      (fun _ place => hintPac_bti (hintPacContext_sp next place))
      (fun _ place => hintPac_sign true (hintPacContext_sp next place))).1
    apply noME_iff.2
    intro error final failed
    exact (noME_iff.1 checked) error final (edge.symm.trans failed)
  · have route := congrFun (show ExecuteA64 (real := real) (Hint.raw 3#4 2#3) =
        ExecuteA64 (real := real) (Hint.raw 3#4 2#3) from rfl) t
    clear route
    rw [represent 3#4 2#3 hp.1 hp.2]
    have edge := retry_pacibz (real := real) s ctx.live
    let u := {t with regs := Register.SEE.set 714 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 714
    have checked := pacZDecode_noME false u next.config (hintPac_bti next) (sign false 714)
    apply noME_iff.2
    intro error final failed
    exact (noME_iff.1 checked) error final (edge.symm.trans failed)
  · have route := congrFun (show ExecuteA64 (real := real) (Hint.raw 3#4 3#3) =
        ExecuteA64 (real := real) (Hint.raw 3#4 3#3) from rfl) t
    clear route
    rw [represent 3#4 3#3 hp.1 hp.2]
    have edge := retry_pacibsp (real := real) s ctx.live
    let u := {t with regs := Register.SEE.set 714 t.regs}
    have next : HintPacContext u := hintPacContext_setSEE t cfg 714
    have checked := (pacSpDecode_noME false u next.config
      (fun _ place => hintPac_bti (hintPacContext_sp next place))
      (fun _ place => hintPac_sign false (hintPacContext_sp next place))).1
    apply noME_iff.2
    intro error final failed
    exact (noME_iff.1 checked) error final (edge.symm.trans failed)

/-- The actual GB10 HINT path covers wait, retry and ordinary selectors on the signed VHE scope. -/
theorem gb10_hint_noME_vhe {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (debug : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (nonSecure : NonSecureCycle s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (Hint.encode x)) s := by
  apply gb10_hint_noME_of_retry x s ready debug encoding shape.hardware.full
  exact hintPac_retry x s ⟨⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
    ready.implementationParameters⟩, Debug.UserCtx.of_ready ready, haltedAt_of_off (s := s) debug,
    catchQuiet_of_off s s debug ⟨rfl, rfl, rfl, rfl⟩, encoding, shape, t1sz, nonSecure⟩


end IsaWitness.Chip.GB10
end
