/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddress
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport

public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddressBase
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section

/-! # Bookkeeping writes keep translation scope and the release walk queries

The instruction fetch and the per-instruction setup (`userMid`) change only the bookkeeping fields
`CycleExecuteFrames.bookkeepingReg` names: step, branch-type and guarded-page flags, the current
instruction record, and the PMU/SPE/BRBE sample state. Translation does not read them. So `cfgAt`,
`InScope` and the stage-1 walk queries are the same before and after such a write. With `SeeScope`
this carries translation scope from a pre-fetch cut to the decode-prefix state without evaluating
any concrete register file. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.UserView.CycleExecuteFrames (bookkeepingReg BookKeep)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.Std.UserView.BookScope

#prop_gen ArmFull.Functions.TranslationRegime BookKeep BookScopeAuto by write_keep_inst_tac
  BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled BookKeep BookScopeAuto by write_keep_inst_tac
  BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.EL2Enabled BookKeep BookScopeAuto by write_keep_inst_tac BookKeep
  BookScopeAuto
#prop_gen ArmFull.Functions.HaveRME BookKeep BookScopeAuto by write_keep_inst_tac BookKeep
  BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams BookKeep BookScopeAuto by write_keep_inst_tac
  BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG BookKeep BookScopeAuto by write_keep_inst_tac BookKeep
  BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled BookKeep BookScopeAuto by write_keep_inst_tac
  BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ BookKeep BookScopeAuto by write_keep_inst_tac
  BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ BookKeep BookScopeAuto by write_keep_inst_tac BookKeep
  BookScopeAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR BookKeep BookScopeAuto by
  write_keep_inst_tac BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD BookKeep BookScopeAuto by write_keep_inst_tac BookKeep
  BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR BookKeep BookScopeAuto by write_keep_inst_tac BookKeep
  BookScopeAuto
#prop_gen ArmFull.Functions.Have52BitPAExt BookKeep BookScopeAuto by write_keep_inst_tac BookKeep
  BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_PAMax BookKeep BookScopeAuto by write_keep_inst_tac BookKeep
  BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize BookKeep BookScopeAuto by
  write_keep_inst_tac BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled BookKeep BookScopeAuto by write_keep_inst_tac
  BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled BookKeep BookScopeAuto by write_keep_inst_tac
  BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean BookKeep BookScopeAuto by write_keep_inst_tac BookKeep
  BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults BookKeep BookScopeAuto by write_keep_inst_tac
  BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions BookKeep BookScopeAuto by
  write_keep_inst_tac BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint BookKeep BookScopeAuto by
  write_keep_inst_tac BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.CurrentSecurityState BookKeep BookScopeAuto by write_keep_inst_tac
  BookKeep BookScopeAuto

/-- The translation configuration does not read the bookkeeping fields. -/
theorem cfgAt_Book (s : State) (r : Regs) (va : BitVec 64) :
    cfgAt (W bookkeepingReg r s) va = cfgAt s va := by
  unfold cfgAt
  simp only [CycleAddress.runVal_write ((BookKeep.iff _).1
    (BookScopeAuto.ArmFull.Functions.TranslationRegime _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1
      (BookScopeAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.EL2Enabled _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.HaveRME _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1
      (BookScopeAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_HaveS1TG
      _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1
      (BookScopeAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1
      (BookScopeAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_MaxTxSZ
      _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1
      (BookScopeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1EPD _
      _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1TTBR _
      _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.Have52BitPAExt
      _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_PAMax
      _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1
      (BookScopeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1
      (BookScopeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1
      (BookScopeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.__IMPDEF_boolean
      _)),
    CycleAddress.runVal_write ((BookKeep.iff _).1
      (BookScopeAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W bookkeepingReg r s).regs = Register.__tlb_enabled.get s.regs
      from rfl,
    show Register.TCR_EL1.get (W bookkeepingReg r s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W bookkeepingReg r s).regs = Register.TCR_EL2.get s.regs from rfl]

/-- A data or fetch access stays in translation scope across a bookkeeping write. -/
theorem inScope_Book {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (r : Regs)
    (hs : InScope s va acc c) : InScope (W bookkeepingReg r s) va acc c := by
  refine {
    cfg := ?_
    el0 := hs.el0
    nonsecure := hs.nonsecure
    kind := hs.kind
    plain := hs.plain
    s1on := ?_
    execEL0 := hs.execEL0
    aarch64 := hs.aarch64
    aa64el0 := hs.aa64el0
    noA32 := hs.noA32
    curSS := ?_
    noSPE := hs.noSPE
    debugQuiet := ?_
    descMem := hs.descMem }
  · simpa only [cfgAt_Book] using hs.cfg
  · simpa only [CycleAddress.runVal_write
      ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
  · simpa only [CycleAddress.runVal_write
      ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
  · simpa only [CycleAddress.runVal_write
      ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
      CycleAddress.runVal_write
      ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
      show Register.MDSCR_EL1.get (W bookkeepingReg r s).regs = Register.MDSCR_EL1.get s.regs
        from rfl] using hs.debugQuiet

/-- The stage-1 walk queries do not read the bookkeeping fields. -/
theorem walkQueries_Book (s : State) (r : Regs) (regime : Regime) (ss : SecurityState) (va : BitVec
  64) :
    runVal (AArch64_GetS1TTWParams regime ss va) (W bookkeepingReg r s) =
        runVal (AArch64_GetS1TTWParams regime ss va) s ∧
      runVal (AArch64_S1EPD regime va) (W bookkeepingReg r s) = runVal (AArch64_S1EPD regime va) s ∧
      runVal (AArch64_S1TTBR regime va) (W bookkeepingReg r s) = runVal (AArch64_S1TTBR regime va)
        s :=
  ⟨CycleAddress.runVal_write ((BookKeep.iff _).1
    (BookScopeAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)) r s,
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1EPD _
      _)) r s,
    CycleAddress.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1TTBR _
      _)) r s⟩


end IsaWitness.Std.UserView.BookScope
