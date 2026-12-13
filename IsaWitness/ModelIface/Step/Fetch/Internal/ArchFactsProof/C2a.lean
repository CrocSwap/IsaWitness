/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2aWalkParams
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Step.Shims

/-!
# C2a: register locality of the translation configuration

Every query `cfgAt` makes reads only `translationControlLocs` (`C2aClosure`, `C2aWalkParams`); its
    direct reads
(`__tlb_enabled`, `TCR_EL1`, `TCR_EL2`) are in the list. Agreement on the list with the same
    non-register state
gives equal query values, and `cfgAt` reads nothing but registers
    (`Translate.Proof.cfgAt_regs_only`).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
    IsaWitness.Std.Kit.Closure
open IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Translate

@[expose] public section

namespace IsaWitness.Std.ArchFacts.C2a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem runVal_agree {α : Type} {q : SailM α}
    (h : ActionRequires translationControlLocs q) {s m : State}
    (ha : Agree translationControlLocs s.regs m.regs) (hm : SameNonRegs s m) : runVal q m = runVal q
        s :=
      by
  have r := actionRequires_run h (fun l hl => hl) s m ha hm
  unfold runVal
  cases hs : q s <;> cases ht : q m <;> rw [hs, ht] at r <;> simp only [ResRel] at r
  all_goals first | (simp only [r.1]) | rfl | exact r.elim

/-- `cfgAt` sees only the registers in `translationControlLocs` (same non-register state). -/
private theorem cfgAt_agree (s m : State) (va : BitVec 64)
    (ha : Agree translationControlLocs s.regs m.regs) (hm : SameNonRegs s m) :
    cfgAt m va = cfgAt s va := by
  have E {α : Type} {q : SailM α} (h : ActionRequires translationControlLocs q) : runVal q m =
      runVal q s := runVal_agree h ha hm
  have tlb : Register.__tlb_enabled.get m.regs = Register.__tlb_enabled.get s.regs :=
    (agree_bBool ha _ (by decide)).symm
  have tcr1 : Register.TCR_EL1.get m.regs = Register.TCR_EL1.get s.regs :=
    (agree_b64 ha _ (by decide)).symm
  have tcr2 : Register.TCR_EL2.get m.regs = Register.TCR_EL2.get s.regs :=
    (agree_b64 ha _ (by decide)).symm
  have e_s1en : ∀ r, runVal (AArch64_S1Enabled r .AccessType_GPR) m = runVal
      (AArch64_S1Enabled r .AccessType_GPR) s :=
    fun r => E (q_s1en r)
  have e_el2 : runVal (EL2Enabled ()) m = runVal (EL2Enabled ()) s :=
    E (Leaf.ArmFull.Functions.EL2Enabled ())
  have e_rme : runVal (HaveRME ()) m = runVal (HaveRME ()) s := E q_rme
  have e_tg : ∀ g, runVal (AArch64_HaveS1TG g) m = runVal (AArch64_HaveS1TG g) s :=
    fun g => E (q_tg g)
  have e_poe : ∀ r nv, runVal (AArch64_S1E0POEnabled r nv) m = runVal (AArch64_S1E0POEnabled r nv) s
      :=
    fun r nv => E (q_poe r nv)
  have e_min : ∀ r a b g, runVal (AArch64_S1MinTxSZ r a b g) m = runVal (AArch64_S1MinTxSZ r a b g)
      s :=
    fun r a b g => E (q_mintx r a b g)
  have e_max : ∀ g, runVal (AArch64_MaxTxSZ g) m = runVal (AArch64_MaxTxSZ g) s :=
    fun g => E (q_maxtx g)
  have e_res : ∀ b, runVal (S1ConstrainUnpredictableRESMAIR b true) m =
      runVal (S1ConstrainUnpredictableRESMAIR b true) s := fun b => E (q_resmair b)
  have e_epd : ∀ r v, runVal (AArch64_S1EPD r v) m = runVal (AArch64_S1EPD r v) s :=
    fun r v => E (q_epd r v)
  have e_lpa : runVal (Have52BitPAExt ()) m = runVal (Have52BitPAExt ()) s := E q_lpa
  have e_pamax : runVal (AArch64_PAMax ()) m = runVal (AArch64_PAMax ()) s := E q_pamax
  have e_pas : ∀ a p g, runVal (AArch64_PhysicalAddressSize a p g) m = runVal
      (AArch64_PhysicalAddressSize a p g) s :=
    fun a p g => E (q_pasize a p g)
  have e_dc : ∀ r, runVal (AArch64_S1DCacheEnabled r) m = runVal (AArch64_S1DCacheEnabled r) s :=
    fun r => E (q_dc r)
  have e_ic : ∀ r, runVal (AArch64_S1ICacheEnabled r) m = runVal (AArch64_S1ICacheEnabled r) s :=
    fun r => E (q_ic r)
  have e_imp : runVal (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") m =
      runVal (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") s := E q_impdef
  have e_nt : ∀ x, runVal (AArch64_BlocknTFaults 0#1 x) m = runVal (AArch64_BlocknTFaults 0#1 x) s
      :=
    fun x => E (q_nt x)
  unfold cfgAt
  rw [E q_regime]
  cases hr : runVal (TranslationRegime EL0) s with
  | none => dsimp only [Bind.bind, Option.bind]
  | some r =>
    cases r
    case Regime_EL10 =>
      have e_wp := E (q_wp_EL10 va)
      have e_tt := E (q_ttbr .Regime_EL10 va rfl)
      dsimp only [Bind.bind, Option.bind]
      simp only [e_s1en, e_el2, e_rme, e_tg, e_poe, e_min, e_max, e_res, e_epd, e_lpa, e_pamax,
                 e_pas, e_dc,
        e_ic, e_imp, e_nt, e_wp, e_tt, tlb, tcr1, tcr2]
    case Regime_EL20 =>
      have e_wp := E (q_wp_EL20 va)
      have e_tt := E (q_ttbr .Regime_EL20 va rfl)
      dsimp only [Bind.bind, Option.bind]
      simp only [e_s1en, e_el2, e_rme, e_tg, e_poe, e_min, e_max, e_res, e_epd, e_lpa, e_pamax,
                 e_pas, e_dc,
        e_ic, e_imp, e_nt, e_wp, e_tt, tlb, tcr1, tcr2]
    all_goals simp [need, isV1Regime, Option.bind]


private theorem cfgAtControlLocal_list (s s' : State) (va : BitVec 64)
    (h : Agree translationControlLocs s.regs s'.regs) :
    cfgAt s' va = cfgAt s va := by
  let m : State := { s with regs := s'.regs }
  have h1 : cfgAt s' va = cfgAt m va := Proof.cfgAt_regs_only m s' va rfl
  rw [h1]
  exact cfgAt_agree s m va h rfl

end IsaWitness.Std.ArchFacts.C2a

namespace IsaWitness.Std.ArchFacts

/-- **C2a** (register locality of the configuration). -/
theorem cfgAtControlLocal : CfgAtControlLocal := C2a.cfgAtControlLocal_list

end IsaWitness.Std.ArchFacts

end
