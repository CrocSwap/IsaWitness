/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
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
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
 
/-!
# C2a, part 1: each configuration query reads only `translationControlLocs`

`ActionRequires translationControlLocs` for every model query `cfgAt` makes (`q_*`), by the
    syntactic read
closure of `Kit.Closure.RL`. Leaves: the regime queries (`UserView.RegimeAgreement`), a `PSTATE`
    read whose
continuation uses only `EL` and `nRW` (`pstate_bind`), and register reads in the list (`c2_read`).
    Dead
IMPLEMENTATION DEFINED dispatch branches are pruned by deciding their closed string conditions.
    `S1TTBR` is
covered for the two regimes `cfgAt` admits (EL1&0, EL2&0); the walk parameters are in
    `C2aWalkParams`.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
    IsaWitness.Std.Kit.Closure
open IsaWitness.Std.Kit.Closure.RL

@[expose] public section

namespace IsaWitness.Std.ArchFacts.C2a
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

theorem closed : ClosedRL (Agree translationControlLocs)
    (fun {α : Type} (p : SailM α) => ActionRequires translationControlLocs p) :=
  actionRequires_closed translationControlLocs

private theorem useRegime {V : List Loc}
    (mem : ∀ l ∈ translationControlLocs, l ∈ V) : ∀ l ∈ regimeReads, l ∈ V := by
  intro l hl
  exact mem l (by revert l; decide)

/-- A `PSTATE` read whose continuation uses only `EL` and `nRW`. -/
theorem pstate_bind {α : Type} (k : ProcState → SailM α)
    (hk : ∀ p q : ProcState, p.EL = q.EL → p.nRW = q.nRW → k p = k q)
    (h : ∀ p, ActionRequires translationControlLocs (k p)) : ActionRequires translationControlLocs
        (readReg Register.PSTATE >>= k) :=
      by
  unfold ActionRequires
  intro V mem s t ha hm
  have e1 := SimdAccess.agree_pstateField ha .EL (mem _ (by decide))
  have e2 := SimdAccess.agree_pstateField ha .nRW (mem _ (by decide))
  change ResRel V SameNonRegs (k s.regs.PSTATE s) (k t.regs.PSTATE t)
  rw [hk s.regs.PSTATE t.regs.PSTATE e1 e2]
  exact actionRequires_run (h _) mem s t ha hm

theorem agree_b2 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (k : Bank_BitVec_2)
    (hm : Loc.bBitVec_2 k ∈ ls) : r.bank_BitVec_2 k = r'.bank_BitVec_2 k := by
  have := congrArg (fun q : Regs => q.bank_BitVec_2 k) (h _ hm); simpa [Loc.copy] using this

theorem agree_b128 {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (k : Bank_BitVec_128)
    (hm : Loc.bBitVec_128 k ∈ ls) : r.bank_BitVec_128 k = r'.bank_BitVec_128 k := by
  have := congrArg (fun q : Regs => q.bank_BitVec_128 k) (h _ hm); simpa [Loc.copy] using this

scoped macro "c2_read" : tactic => `(tactic| (
  intro a b h
  first
  | exact agree_b64 h _ (by decide)
  | exact agree_b32 h _ (by decide)
  | exact agree_bBool h _ (by decide)
  | exact SimdReg.agree_bInt h _ (by decide)
  | exact agree_b2 h _ (by decide)
  | exact agree_b128 h _ (by decide)
  | exact SimdAccess.agree_features h (by decide)
  | (trace_state; fail "c2_read: register outside the list")))

theorem Leaf.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    ActionRequires translationControlLocs (IsFeatureImplemented f) := by
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem Leaf.ArmFull.Functions.HaveEL (el : BitVec 2) : ActionRequires translationControlLocs
    (HaveEL el) :=
  by
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useRegime mem) el

theorem Leaf.ArmFull.Functions.EL2Enabled (u : Unit) : ActionRequires translationControlLocs
    (EL2Enabled u) :=
  by
  cases u
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useRegime mem)

theorem Leaf.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) : ActionRequires
    translationControlLocs (ELUsingAArch32 el) :=
  by
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact elUsingAny_agreement (useRegime mem) el

theorem Leaf.ArmFull.Functions.IsInHost (u : Unit) : ActionRequires translationControlLocs
    (IsInHost u) :=
  by
  cases u
  show ActionRequires translationControlLocs _
  unfold ActionRequires
  intro V mem
  exact isInHost_agreement (useRegime mem)

scoped macro "c2_route" : tactic => `(tactic| repeat'
  first
  | (ev_head Bind.bind; refine pstate_bind _ (fun p q h1 h2 => by simp only [h1, h2]) (fun _ => ?_))
  | (ev_head ite; simp (config := { decide := true }) only [ite_true, ite_false, Bool.false_eq_true,
                                                            ↓reduceIte])
  | rl_heads closed resolving c2_read
  | ev_known_i IsaWitness.Std.ArchFacts.C2a.Leaf
  | rl_prims closed resolving c2_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem q_regime : ActionRequires translationControlLocs (TranslationRegime EL0) := by
  unfold TranslationRegime
  c2_route

theorem q_s1en (r : Regime) : ActionRequires translationControlLocs
    (AArch64_S1Enabled r AccessType.AccessType_GPR) :=
  by
  unfold AArch64_S1Enabled
  c2_route

theorem q_rme : ActionRequires translationControlLocs (HaveRME ()) := by
  unfold HaveRME
  c2_route

theorem q_tg (tg : TGx) : ActionRequires translationControlLocs (AArch64_HaveS1TG tg) := by
  unfold AArch64_HaveS1TG
  c2_route

theorem q_poe (r : Regime) (nv : BitVec 1) : ActionRequires translationControlLocs
    (AArch64_S1E0POEnabled r nv) :=
  by
  unfold AArch64_S1E0POEnabled
  c2_route

theorem q_mintx (r : Regime) (a b : BitVec 1) (tg : TGx) : ActionRequires translationControlLocs
    (AArch64_S1MinTxSZ r a b tg) :=
  by
  unfold AArch64_S1MinTxSZ
  c2_route

theorem q_maxtx (tg : TGx) : ActionRequires translationControlLocs (AArch64_MaxTxSZ tg) := by
  unfold AArch64_MaxTxSZ
  c2_route

theorem q_resmair (b : BitVec 8) : ActionRequires translationControlLocs
    (S1ConstrainUnpredictableRESMAIR b true) :=
  by
  unfold S1ConstrainUnpredictableRESMAIR
  c2_route

theorem q_epd (r : Regime) (va : BitVec 64) : ActionRequires translationControlLocs
    (AArch64_S1EPD r va) :=
  by
  unfold AArch64_S1EPD
  c2_route

theorem q_ttbr (r : Regime) (va : BitVec 64) (h : Translate.isV1Regime r = true) :
    ActionRequires translationControlLocs (AArch64_S1TTBR r va) := by
  cases r <;> simp only [Translate.isV1Regime, Bool.false_eq_true] at h <;>
      (unfold AArch64_S1TTBR; c2_route)

theorem q_lpa : ActionRequires translationControlLocs (Have52BitPAExt ()) := by
  unfold Have52BitPAExt
  c2_route

theorem q_pamax : ActionRequires translationControlLocs (AArch64_PAMax ()) := by
  unfold AArch64_PAMax
  c2_route

theorem q_pasize (a : BitVec 1) (ps : BitVec 3) (tg : TGx) : ActionRequires translationControlLocs
    (AArch64_PhysicalAddressSize a ps tg) :=
  by
  unfold AArch64_PhysicalAddressSize
  c2_route

theorem q_dc (r : Regime) : ActionRequires translationControlLocs (AArch64_S1DCacheEnabled r) := by
  unfold AArch64_S1DCacheEnabled
  c2_route

theorem q_ic (r : Regime) : ActionRequires translationControlLocs (AArch64_S1ICacheEnabled r) := by
  unfold AArch64_S1ICacheEnabled
  c2_route

theorem q_impdef : ActionRequires translationControlLocs
    (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") :=
  by
  unfold __IMPDEF_boolean
  c2_route

theorem q_nt (x : BitVec 64) : ActionRequires translationControlLocs (AArch64_BlocknTFaults 0#1 x)
    :=
  by
  unfold AArch64_BlocknTFaults
  c2_route

end IsaWitness.Std.ArchFacts.C2a

end
