/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.SequentialAgreement
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

/-! Agreement for execution-state, host, and exception-level queries. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 900000

open Regime SimdAccess

-- `regimeReads` is declared by its owner `Cycle.Interface.S3.CensusDefs` (D821).

structure RegimeInputs (a b : Regs) : Prop where
  feat : a.FeatureImpl = b.FeatureImpl
  scr : Register.SCR.get a = Register.SCR.get b
  scr3 : Register.SCR_EL3.get a = Register.SCR_EL3.get b
  hcr : Register.HCR_EL2.get a = Register.HCR_EL2.get b
  el : a.PSTATE.EL = b.PSTATE.EL
  nrw : a.PSTATE.nRW = b.PSTATE.nRW

theorem regimeInputs {V : List Loc} (mem : ∀ l ∈ regimeReads, l ∈ V)
    {a b : Regs} (ha : Agree V a b) : RegimeInputs a b := by
  refine ⟨agree_features ha (mem _ (by decide)), ?_,
    agree_b64 ha .SCR_EL3 (mem _ (by decide)), agree_b64 ha .HCR_EL2 (mem _ (by decide)),
    SimdAccess.agree_pstateField ha .EL (mem _ (by decide)),
    SimdAccess.agree_pstateField ha .nRW (mem _ (by decide))⟩
  exact agree_b32 ha .SCR (mem _ (by decide))

theorem RegimeInputs.haveEl {a b : Regs} (h : RegimeInputs a b) (el : BitVec 2) :
    Regime.haveEL a el = Regime.haveEL b el := by
  simp only [Regime.haveEL, featureAt_congr h.feat]

theorem RegimeInputs.haveA64 {a b : Regs} (h : RegimeInputs a b) :
    Regime.haveAArch64 a = Regime.haveAArch64 b := by
  simp only [Regime.haveAArch64, featureAt_congr h.feat]

theorem RegimeInputs.haveA32El {a b : Regs} (h : RegimeInputs a b) (el : BitVec 2) :
    Regime.haveAArch32EL a el = Regime.haveAArch32EL b el := by
  simp only [Regime.haveAArch32EL, featureAt_congr h.feat]

theorem RegimeInputs.scrGen {a b : Regs} (h : RegimeInputs a b) :
    Regime.scrGen a = Regime.scrGen b := by
  simp only [Regime.scrGen, h.haveA64, h.scr, h.scr3]

def RelatedQuery {α : Type} (left right : α × State) : Prop :=
  left.1 = right.1 ∧ SameNonRegs left.2 right.2

theorem draw8_run (s : State) : Regime.drawBool 8 s =
    oracleChoiceSource.chooseAt .bool (nextLabel 8 s) s.choiceState := by
  have h := Regime.unknownBool_run s
  change EStateM.Result.ok (oracleChoiceSource.chooseAt .bool (nextLabel 8 s) s.choiceState)
    (bumpState 8 s) = .ok (Regime.drawBool 8 s) (bumpState 8 s) at h
  exact (EStateM.Result.ok.inj h).1.symm

theorem draw8_agree (s t : State) (hm : SameNonRegs s t) :
    Regime.drawBool 8 s = Regime.drawBool 8 t := by
  have hc : s.choiceState = t.choiceState :=
    @congrArg State _ { s with regs := t.regs } t (fun u => u.choiceState) hm
  have hn := (sameNonRegs_bump 8 s t hm).2
  simp only [draw8_run, hc, hn]

omit [ModelIface.Step.StepFacts] in
private theorem RelatedQuery.ite {α : Type} {c : Bool} {a1 b1 a2 b2 : α × State}
    (h1 : RelatedQuery a1 a2) (h2 : RelatedQuery b1 b2) :
    RelatedQuery (if c = true then a1 else b1) (if c = true then a2 else b2) := by
  cases c <;> assumption

theorem elK_agree (el : BitVec 2) (secure : Bool) (s t : State)
    (ha : RegimeInputs s.regs t.regs) (hm : SameNonRegs s t) :
    RelatedQuery (elK el secure s) (elK el secure t) := by
  have hm1 := (sameNonRegs_bump 8 s t hm).1
  have hm2 := (sameNonRegs_bump 8 _ _ hm1).1
  have hf := featureAt_congr ha.feat
  have hd1 := draw8_agree s t hm
  have hd2 := draw8_agree (bumpState 8 s) (bumpState 8 t) hm1
  unfold elK
  dsimp only
  rw [ha.haveA32El el, ha.haveA64, ha.haveEl EL3, ha.haveEl EL2,
    ha.scr3, ha.hcr, ha.el, ha.nrw, hf .FEAT_SEL2, hf .FEAT_VHE, hd1, hd2]
  exact RelatedQuery.ite ⟨rfl, hm⟩
    (RelatedQuery.ite ⟨rfl, hm⟩
      (RelatedQuery.ite ⟨rfl, hm⟩
        (RelatedQuery.ite ⟨rfl, hm2⟩ ⟨rfl, hm1⟩)))

theorem secureBelow_agree (s t : State) (ha : RegimeInputs s.regs t.regs)
    (hm : SameNonRegs s t) : RelatedQuery (isSecureBelowEL3 s) (isSecureBelowEL3 t) := by
  have hf := featureAt_congr ha.feat
  unfold isSecureBelowEL3
  rw [ha.haveEl EL3, ha.haveEl EL2, ha.haveA64, ha.scrGen, hf]
  exact RelatedQuery.ite ⟨rfl, (sameNonRegs_bump 490 s t hm).1⟩
    (RelatedQuery.ite ⟨rfl, hm⟩ ⟨rfl, hm⟩)

theorem elUsing_agree (el : BitVec 2) (s t : State) (ha : RegimeInputs s.regs t.regs)
    (hm : SameNonRegs s t) : RelatedQuery (elUsing el s) (elUsing el t) := by
  have below := secureBelow_agree s t ha hm
  have sb := isSecureBelowEL3_regs s
  have tb := isSecureBelowEL3_regs t
  have read : RegimeInputs (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)).regs
      (bumpState 488 (bumpState 487 (isSecureBelowEL3 t).2)).regs := by
    simpa only [bump_regs, sb, tb] using ha
  have ends := (sameNonRegs_bump 488 _ _ (sameNonRegs_bump 487 _ _ below.2).1).1
  have paired := elK_agree el (isSecureBelowEL3 t).1 _ _ read ends
  unfold elUsing
  dsimp only
  rw [below.1]
  exact ⟨congrArg Prod.snd paired.1, paired.2⟩

theorem elUsing_nonzero_agreement {V : List Loc} (mem : ∀ l ∈ regimeReads, l ∈ V)
    (el : BitVec 2) (nonzero : el ≠ EL0) :
    ActionAgreement V SameNonRegs (ELUsingAArch32 el) := by
  intro s t ha hm
  rw [elUsing_run el s nonzero, elUsing_run el t nonzero]
  have eq := elUsing_agree el s t (regimeInputs mem ha) hm
  have rs := elUsing_regs el s
  have rt := elUsing_regs el t
  exact ⟨eq.1, rs.symm ▸ rt.symm ▸ ha, eq.2⟩

theorem elSecure2_agree (s t : State) (ha : RegimeInputs s.regs t.regs)
    (hm : SameNonRegs s t) : RelatedQuery (isSecureEL2Enabled s) (isSecureEL2Enabled t) := by
  have hf := featureAt_congr ha.feat
  unfold isSecureEL2Enabled
  rw [ha.haveEl EL2, ha.haveEl EL3, hf, ha.scr3]
  have e := elUsing_agree EL3 s t ha hm
  exact RelatedQuery.ite
    (RelatedQuery.ite
      ⟨congrArg (fun b => !b && _get_SCR_EL3_Type_EEL2 (Register.SCR_EL3.get t.regs) == 1#1) e.1,
        e.2⟩
      ⟨rfl, hm⟩)
    ⟨rfl, hm⟩

theorem el2_agree (s t : State) (ha : RegimeInputs s.regs t.regs)
    (hm : SameNonRegs s t) : RelatedQuery (el2Enabled s) (el2Enabled t) := by
  have hB := (sameNonRegs_bump 490 s t hm).1
  unfold el2Enabled
  rw [ha.haveEl EL2, ha.haveEl EL3, ha.scrGen]
  exact RelatedQuery.ite
    (RelatedQuery.ite ⟨rfl, hm⟩
      (RelatedQuery.ite ⟨rfl, hB⟩ (elSecure2_agree _ _ ha hB)))
    ⟨rfl, hm⟩

public theorem el2Enabled_agreement {V : List Loc} (mem : ∀ l ∈ regimeReads, l ∈ V) :
    ActionAgreement V SameNonRegs (EL2Enabled ()) := by
  intro s t ha hm
  rw [el2Enabled_run, el2Enabled_run]
  have h := el2_agree s t (regimeInputs mem ha) hm
  have rs := el2Enabled_regs s
  have rt := el2Enabled_regs t
  exact ⟨h.1, rs.symm ▸ rt.symm ▸ ha, h.2⟩

public theorem feature_agreement {V : List Loc}
    (has : Loc.field .FeatureImpl ∈ V) (f : Feature) :
    ActionAgreement V SameNonRegs (IsFeatureImplemented f) := by
  intro s t ha hm
  rw [feature_run, feature_run]
  exact ⟨featureAt_congr (agree_features ha has) f, ha, hm⟩

public theorem readEl_agreement {α : Type} {V : List Loc}
    (has : Loc.pstate .EL ∈ V) (next : BitVec 2 → SailM α)
    (finish : ∀ el, ActionAgreement V SameNonRegs (next el)) :
    ActionAgreement V SameNonRegs (do let p ← readReg Register.PSTATE; next p.EL) := by
  intro s t ha hm
  have h := SimdAccess.agree_pstateField ha .EL has
  change s.regs.PSTATE.EL = t.regs.PSTATE.EL at h
  change ResRel V SameNonRegs (next s.regs.PSTATE.EL s) (next t.regs.PSTATE.EL t)
  rw [h]
  exact finish _ s t ha hm

theorem read64_agreement {α : Type} {V : List Loc}
    (reg : Bank_BitVec_64) (has : Loc.bBitVec_64 reg ∈ V) (next : BitVec 64 → SailM α)
    (finish : ∀ value, ActionAgreement V SameNonRegs (next value)) :
    ActionAgreement V SameNonRegs (readReg (Regs.ref_BitVec_64 reg) >>= next) := by
  intro s t ha hm
  change ResRel V SameNonRegs (next (s.regs.bank_BitVec_64 reg) s)
      (next (t.regs.bank_BitVec_64 reg) t)
  rw [agree_b64 ha reg has]
  exact finish _ s t ha hm

def hostMode (el : BitVec 2) : SailM Bool := do
  let host ← HaveVirtHostExt ()
  if !host then pure false else do
    let a32 ← ELUsingAArch32 EL2
    if a32 then pure false else
      if el == EL3 then pure false else
        if el == EL2 then do
          let enabled ← EL2Enabled ()
          if enabled then do
            let hcr ← readReg Register.HCR_EL2
            pure (_get_HCR_EL2_Type_E2H hcr == 1#1)
          else pure false
        else if el == EL1 then pure false else
          if el == EL0 then do
            let enabled ← EL2Enabled ()
            if enabled then do
              let hcr ← readReg Register.HCR_EL2
              pure ((_get_HCR_EL2_Type_E2H hcr +++ _get_HCR_EL2_Type_TGE hcr) == 0b11#2)
            else pure false
          else do
            Unreachable ()
            undefined_bool_at (← occLabel 563) ()

theorem hostMode_exact (el : BitVec 2) : ELIsInHost el = hostMode el := by
  unfold ELIsInHost hostMode
  simp only [bind_assoc, pure_bind]
  funext s
  cases h : HaveVirtHostExt () s with
  | error e u => simp only [bind, EStateM.bind, h]
  | ok host u =>
    cases host <;> simp only [bind, EStateM.bind, h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
    rfl

theorem hostField_agreement {V : List Loc} (mem : ∀ l ∈ regimeReads, l ∈ V)
    (f : BitVec 64 → Bool) :
    ActionAgreement V SameNonRegs (do let r ← readReg Register.HCR_EL2; pure (f r)) :=
  read64_agreement .HCR_EL2 (mem _ (by decide)) (fun v => pure (f v))
      (fun _ => ActionAgreement.pure _)

theorem unreachable_agreement {V : List Loc} :
    ActionAgreement V SameNonRegs
      (do Unreachable (); undefined_bool_at (← occLabel 563) () : SailM Bool) := by
  intro s t ha hm
  exact ⟨rfl, ha, hm⟩

public theorem hostMode_agreement {V : List Loc} (mem : ∀ l ∈ regimeReads, l ∈ V)
    (el : BitVec 2) : ActionAgreement V SameNonRegs (ELIsInHost el) := by
  rw [hostMode_exact]
  unfold hostMode
  refine ActionAgreement.bind (feature_agreement (mem _ (by decide)) .FEAT_VHE) (fun host => ?_)
  cases host
  · exact ActionAgreement.pure false
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ActionAgreement.bind (elUsing_nonzero_agreement mem EL2 el2_ne) (fun a32 => ?_)
    cases a32
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h (f : BitVec 64 → Bool) : ActionAgreement V SameNonRegs (do
          let on ← EL2Enabled ()
          if on then do let value ← readReg Register.HCR_EL2; pure (f value)
          else pure false) := by
        refine ActionAgreement.bind (el2Enabled_agreement mem) (fun on => ?_)
        cases on
        · exact ActionAgreement.pure false
        · exact hostField_agreement mem f
      split
      · exact ActionAgreement.pure false
      · split
        · exact h (fun x => _get_HCR_EL2_Type_E2H x == 1#1)
        · split
          · exact ActionAgreement.pure false
          · split
            · exact h (fun x => (_get_HCR_EL2_Type_E2H x +++ _get_HCR_EL2_Type_TGE x) == 0b11#2)
            · exact unreachable_agreement
    · exact ActionAgreement.pure false

public theorem isInHost_agreement {V : List Loc} (mem : ∀ l ∈ regimeReads, l ∈ V) :
    ActionAgreement V SameNonRegs (IsInHost ()) :=
  readEl_agreement (mem _ (by decide)) _ (hostMode_agreement mem)

theorem elStateAny_run (el : BitVec 2) (secure : Bool) (s : State) :
    ELStateUsingAArch32 el secure s =
      let result := elK el secure (bumpState 488 (bumpState 487 s))
      if result.1.1 then .ok result.1.2 result.2
      else .error (.Assertion "sail-inputs/03-v8_base.sail:3453.16-3453.17") result.2 := by
  unfold ELStateUsingAArch32
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, elK_run]
  cases hPair : (elK el secure (bumpState 488 (bumpState 487 s))).1 with
  | mk known a32 =>
    cases known <;> simp only [hPair, Bool.false_eq_true, ↓reduceIte, ArmFull.assert,
      PreSail.assert, sail_ite_apply, pure_apply, bind, EStateM.bind] <;> rfl

theorem elStateAny_agreement {V : List Loc} (mem : ∀ l ∈ regimeReads, l ∈ V)
    (el : BitVec 2) (secure : Bool) : ActionAgreement V SameNonRegs (ELStateUsingAArch32 el secure)
        :=
      by
  intro s t ha hm
  rw [elStateAny_run, elStateAny_run]
  let s' := bumpState 488 (bumpState 487 s)
  let t' := bumpState 488 (bumpState 487 t)
  have h := elK_agree el secure s' t' (regimeInputs mem ha)
    (sameNonRegs_bump 488 _ _ (sameNonRegs_bump 487 _ _ hm).1).1
  have rs := elK_regs el secure s'
  have rt := elK_regs el secure t'
  have ar : Agree V (elK el secure s').2.regs (elK el secure t').2.regs :=
    rs.symm ▸ rt.symm ▸ ha
  change ResRel V SameNonRegs (if (elK el secure s').1.1 then .ok _ _ else .error _ _)
    (if (elK el secure t').1.1 then .ok _ _ else .error _ _)
  rw [h.1]
  split <;> exact ⟨rfl, ar, h.2⟩

public theorem elUsingAny_agreement {V : List Loc} (mem : ∀ l ∈ regimeReads, l ∈ V)
    (el : BitVec 2) : ActionAgreement V SameNonRegs (ELUsingAArch32 el) := by
  have secure : ActionAgreement V SameNonRegs (IsSecureBelowEL3 ()) := by
    intro s t ha hm
    rw [isSecureBelowEL3_run, isSecureBelowEL3_run]
    have r := secureBelow_agree s t (regimeInputs mem ha) hm
    exact ⟨r.1, (isSecureBelowEL3_regs s).symm ▸ (isSecureBelowEL3_regs t).symm ▸ ha, r.2⟩
  exact ActionAgreement.bind secure (elStateAny_agreement mem el)

public theorem allPstate_agree {V : List Loc} {a b : Regs} (ha : Agree V a b)
    (mem : ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V) :
    a.PSTATE = b.PSTATE := by
  have nzcv := ha .nzcv (mem _ (by decide))
  have hN : a.PSTATE.N = b.PSTATE.N :=
    @congrArg Regs _ (Loc.nzcv.copy a b) b (fun r => r.PSTATE.N) nzcv
  have hZ : a.PSTATE.Z = b.PSTATE.Z :=
    @congrArg Regs _ (Loc.nzcv.copy a b) b (fun r => r.PSTATE.Z) nzcv
  have hC : a.PSTATE.C = b.PSTATE.C :=
    @congrArg Regs _ (Loc.nzcv.copy a b) b (fun r => r.PSTATE.C) nzcv
  have hV : a.PSTATE.V = b.PSTATE.V :=
    @congrArg Regs _ (Loc.nzcv.copy a b) b (fun r => r.PSTATE.V) nzcv
  have hD : a.PSTATE.D = b.PSTATE.D := agree_pstateField ha .D (mem _ (by decide))
  have hA : a.PSTATE.A = b.PSTATE.A := agree_pstateField ha .A (mem _ (by decide))
  have hI : a.PSTATE.I = b.PSTATE.I := agree_pstateField ha .I (mem _ (by decide))
  have hF : a.PSTATE.F = b.PSTATE.F := agree_pstateField ha .F (mem _ (by decide))
  have hEXLOCK : a.PSTATE.EXLOCK = b.PSTATE.EXLOCK :=
    agree_pstateField ha .EXLOCK (mem _ (by decide))
  have hPAN : a.PSTATE.PAN = b.PSTATE.PAN := agree_pstateField ha .PAN (mem _ (by decide))
  have hUAO : a.PSTATE.UAO = b.PSTATE.UAO := agree_pstateField ha .UAO (mem _ (by decide))
  have hDIT : a.PSTATE.DIT = b.PSTATE.DIT := agree_pstateField ha .DIT (mem _ (by decide))
  have hTCO : a.PSTATE.TCO = b.PSTATE.TCO := agree_pstateField ha .TCO (mem _ (by decide))
  have hPM : a.PSTATE.PM = b.PSTATE.PM := agree_pstateField ha .PM (mem _ (by decide))
  have hPPEND : a.PSTATE.PPEND = b.PSTATE.PPEND := agree_pstateField ha .PPEND (mem _ (by decide))
  have hBTYPE : a.PSTATE.BTYPE = b.PSTATE.BTYPE := agree_pstateField ha .BTYPE (mem _ (by decide))
  have hZA : a.PSTATE.ZA = b.PSTATE.ZA := agree_pstateField ha .ZA (mem _ (by decide))
  have hSM : a.PSTATE.SM = b.PSTATE.SM := agree_pstateField ha .SM (mem _ (by decide))
  have hALLINT : a.PSTATE.ALLINT = b.PSTATE.ALLINT :=
    agree_pstateField ha .ALLINT (mem _ (by decide))
  have hSS : a.PSTATE.SS = b.PSTATE.SS := agree_pstateField ha .SS (mem _ (by decide))
  have hIL : a.PSTATE.IL = b.PSTATE.IL := agree_pstateField ha .IL (mem _ (by decide))
  have hEL : a.PSTATE.EL = b.PSTATE.EL := agree_pstateField ha .EL (mem _ (by decide))
  have hnRW : a.PSTATE.nRW = b.PSTATE.nRW := agree_pstateField ha .nRW (mem _ (by decide))
  have hSP : a.PSTATE.SP = b.PSTATE.SP := agree_pstateField ha .SP (mem _ (by decide))
  have hQ : a.PSTATE.Q = b.PSTATE.Q := agree_pstateField ha .Q (mem _ (by decide))
  have hGE : a.PSTATE.GE = b.PSTATE.GE := agree_pstateField ha .GE (mem _ (by decide))
  have hSSBS : a.PSTATE.SSBS = b.PSTATE.SSBS := agree_pstateField ha .SSBS (mem _ (by decide))
  have hIT : a.PSTATE.IT = b.PSTATE.IT := agree_pstateField ha .IT (mem _ (by decide))
  have hJ : a.PSTATE.J = b.PSTATE.J := agree_pstateField ha .J (mem _ (by decide))
  have hT : a.PSTATE.T = b.PSTATE.T := agree_pstateField ha .T (mem _ (by decide))
  have hE : a.PSTATE.E = b.PSTATE.E := agree_pstateField ha .E (mem _ (by decide))
  have hM : a.PSTATE.M = b.PSTATE.M := agree_pstateField ha .M (mem _ (by decide))
  generalize a.PSTATE = pa at *
  generalize b.PSTATE = pb at *
  cases pa; cases pb
  congr

public theorem haveEl_agreement {V : List Loc} (mem : ∀ l ∈ regimeReads, l ∈ V) (el : BitVec 2) :
    ActionAgreement V SameNonRegs (HaveEL el) := by
  intro s t ha hm
  rw [haveEL_run, haveEL_run]
  exact ⟨(regimeInputs mem ha).haveEl el, ha, hm⟩

end IsaWitness.Std.UserView
