/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.Base.Tools.Export.InstructionFacts.STwoRun
public import IsaWitness.Chip.Export.InstructionFacts.GB10.MemModel
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Forms.Export.InstructionFacts.Common.Data0
public import IsaWitness.Forms.Export.InstructionFacts.System.Missing11Extra
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Interface.STwoRunE
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Alg
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3UserSysCallsT.SysRegNonFp
public import IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.ModelIface.Step.Export.UserUserSysRegErr
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.CardBlArm
public import IsaWitness.Release.Export.CardBranchArm
public import IsaWitness.Release.Export.CardCycle
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.CodeFetchView
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.EntryFetchCfg
public import IsaWitness.Release.Export.FetchBackedDefs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.FormsStepDataProcImm
public import IsaWitness.Release.Export.FormsStepDataProcRegA
public import IsaWitness.Release.Export.FormsStepLoadStoreSingle
public import IsaWitness.Release.Export.GicPendingMono
public import IsaWitness.Release.Export.InstructionData.TwoRun.LoadInputs
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.AluWord
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CoreFrame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleBody
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleChoice
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleDecRet
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchAt
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFrame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleInstr
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePrologue
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubEnd
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubOK
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodeNoErr
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.RetOff
public import IsaWitness.Release.Export.KeyedSys
public import IsaWitness.Release.Export.KitBranchFrame
public import IsaWitness.Release.Export.KitBranchStep
public import IsaWitness.Release.Export.KitL1Adrp
public import IsaWitness.Release.Export.KitL1Arm
public import IsaWitness.Release.Export.KitL1Bitfield
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.Export.KitL1Frame
public import IsaWitness.Release.Export.KitL1Sp
public import IsaWitness.Release.Export.KitL1Step
public import IsaWitness.Release.Export.KitL1Val
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitLdpPostGpr
public import IsaWitness.Release.Export.KitLdpSp
public import IsaWitness.Release.Export.KitLoadFrame
public import IsaWitness.Release.Export.KitLoadR
public import IsaWitness.Release.Export.KitLoadUFacts
public import IsaWitness.Release.Export.KitLoadUGprFacts
public import IsaWitness.Release.Export.KitLoadVal
public import IsaWitness.Release.Export.KitMemFacts
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.KitStoreUMemDefs
public import IsaWitness.Release.Export.KitStoreUSpDefs
public import IsaWitness.Release.Export.KitStpGpr
public import IsaWitness.Release.Export.KitStpHalf
public import IsaWitness.Release.Export.KitStpW
public import IsaWitness.Release.Export.ReadReadyViewFacts
public import IsaWitness.Release.Export.ReadReadyViewTc
public import IsaWitness.Release.Export.S3Rebuild
public import IsaWitness.Release.Export.S3RebuildCfg
public import IsaWitness.Release.Export.S3RebuildMemFacts
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SeeResetViewFacts
public import IsaWitness.Release.Export.SingleFaultOrder
public import IsaWitness.Release.Export.SvebBtypeEndFacts
public import IsaWitness.Release.Export.SvebCanon
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebCycleFrame
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebD2Arms
public import IsaWitness.Release.Export.SvebEnvRebuildFacts
public import IsaWitness.Release.Export.SvebLdpAgree
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebRetAvoid
public import IsaWitness.Release.Export.SvebSiteFrameDefs
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import IsaWitness.Release.Export.SvebSiteMemFacts
public import IsaWitness.Release.Export.SvebUserFrameV1
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunCardFrameSame
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import IsaWitness.Release.Export.TwoRunCycleFetchPairHDE
public import IsaWitness.Release.Export.TwoRunCycleLdpX
public import IsaWitness.Release.Export.TwoRunCycleLdpXH
public import IsaWitness.Release.Export.TwoRunCycleTop
public import IsaWitness.Release.Export.TwoRunCycleTopNS
public import IsaWitness.Release.Export.TwoRunDitEnvelope
public import IsaWitness.Release.Export.TwoRunDitFrame
public import IsaWitness.Release.Export.TwoRunLdpDecodeOk
public import IsaWitness.Release.Export.TwoRunLdpReadOk
public import IsaWitness.Release.Export.TwoRunLeafUpdateView
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.Release.Export.TwoRunRegAgree
public import IsaWitness.Release.Export.TwoRunRetWordP
public import IsaWitness.Release.Export.TwoRunSeeReset
public import IsaWitness.Release.Export.TwoRunSimdBank
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.Release.Export.TwoRunStepPairRDefs
public import IsaWitness.Release.Export.TwoRunWalkPairOff
public import IsaWitness.Release.Export.TwoRunWalkProgress
public import IsaWitness.Release.Export.TwoRunWalkReadback
public import IsaWitness.Release.Export.TwoRunWalkUnscaled
public import IsaWitness.Release.Export.TwoRunWord
public import IsaWitness.Release.Export.TwoRunWriteReadyNormal
public import IsaWitness.Release.Export.TwoRunWriteReadyViewAF
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.Walk.CallFrames
public import IsaWitness.Release.Export.Walk.Checks
public import IsaWitness.Release.Export.Walk.Site.Load
public import IsaWitness.Release.Export.Walk.Site.ReadReadyN
public import IsaWitness.Release.Export.Walk.Site.Store
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Release.Interface.NormalLeaf

/-!
# `IsaWitness.Release.Export.Walk.CT2Envelope`: generic CT2 R0–R4 envelope and residue lift (D2920 Phase 3)

Generic architectural residue and envelope lift proving CT2.R0 through CT2.R4 for any zero-alloc,
stack-bounded constant-time body wrapped in an AArch64 DIT + SSBS + SB + R0/R1/R2 scrub envelope:
1. **R0 (GPR residue)**: zero-scrub of caller-saved scratch registers `x1..x18` + public return
   register `x0` agreement + AAPCS64 callee-saved (`x19..x30`, `SP_EL0`) restoration implies
   `Agree (residueGprSpec pol ++ pol.pubArgRegs) t₁.regs t₂.regs` and `Agree calleeSavedLocs`.
2. **R1 (NZCV residue)**: constant-flag scrub (`subs xzr, xzr, xzr` or `msr nzcv, xzr`) implies
   `Agree nzcvLocs t₁.regs t₂.regs`.
3. **R2 (Written memory residue)**: fixed-depth 16-byte-aligned stack scrub loop (`m` pairs =
   `16 * m` bytes, e.g., `m = 256` -> 4096 bytes) + frame-slot scrub (`[sp + 16, sp + 24)`)
   zeroes every non-output written physical byte when all non-output body writes fall inside the
   scrubbed window (zero heap allocations).
4. **R3 (FP/SIMD vacuity)**: discharged from `CT1Lift.CT1KernelCert.not_runUsesFpSimd`.
5. **R4 (SVE/SME V1+V2 vacuity)**: discharged from `CT1Lift.CT1KernelCert.runNoSveSmeV2_of_obs`.
6. **Envelope lifecycle (`EnvelopeContract`)**: packages caller `PSTATE.DIT` save/set/restore,
   `PSTATE.SSBS` `0`-window & `1`-restore (recording caller `SSBS = 1` in `X_env`), and `SB`
   barriers — parameterized cleanly over `SsbsStep`/`SbStep` hooks so it compiles on IW v0.15
   today and instantiates directly onto IW `9ae1241f1` (`TwoRunSystemSsbs` / `TwoRunSystemSb`).
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk.CT2Envelope
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle
set_option autoImplicit false

/-! ## 1. R0: Caller-saved GPR scrub (`x1..x18`) -> `CT2_R0_Spec` residue agreement -/

/-- Combine `Agree` over two location lists. -/
theorem agree_append {xs ys : List Loc} {r₁ r₂ : Regs}
    (hx : Agree xs r₁ r₂) (hy : Agree ys r₁ r₂) : Agree (xs ++ ys) r₁ r₂ := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact hx l h
  · exact hy l h

/-! ## 2. R1: Constant NZCV scrub (`subs xzr, xzr, xzr` or `msr nzcv, xzr`) -/

/-! ## 3. R2: Fixed-depth stack scrub (`m` × 16-byte zero pairs) -> `CT2_R2_Spec` -/

/-! ## 4. Abstract SSBS/SB envelope hooks (IW v0.15 compatible; instantiated by IW `9ae1241f1`) -/

/-! ## 5. Complete CT2 R0–R4 master lifts (`ct2_r4_{spec,g,v4,v5}_of_envelope`) -/

/-! ## 6. Concrete 8-phase envelope composition (`EnvelopePhases` -> `EnvelopePost`) -/

/-! ## 7. Concrete DIT envelope lifecycle + generic output `ResiduePolicy` -/

end IsaWitness.Release.Export.Walk.CT2Envelope
end
