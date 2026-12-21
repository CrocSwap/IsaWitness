/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Frame.SeeKeep
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddress
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned

public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddressBase
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! # The decoder's SEE write keeps translation scope, debug-off and the memory premises

A decoder writes `SEE` and advances the oracle counters before it runs an execute body. Nothing that
translation, the debug/profiling-off premise or the memory premises read depends on `SEE`. So
`InScope`, `Debug.Off`, `MemPremises` and the endianness answer carry over from the decoder input to
the decode-prefix state `bumpsState ks {s with regs := Register.SEE.set see s.regs}` at which a
  form's
execute body, and its memory access, run. This follows `CycleAddress`, which does the same for
the fetch prelude's step-advance flags. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Exception.Drive (Same Keeps)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.Std.UserView.SeeScope

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled SeeKeep SeeAuto by write_keep_inst_tac
  SeeKeep SeeAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed SeeKeep SeeAuto by write_keep_inst_tac SeeKeep
  SeeAuto
#prop_gen ArmFull.Functions.EDSCR_read SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.EDECCR_read SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.TranslationRegime SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.EL2Enabled SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.HaveRME SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams SeeKeep SeeAuto by write_keep_inst_tac SeeKeep
  SeeAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled SeeKeep SeeAuto by write_keep_inst_tac SeeKeep
  SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR SeeKeep SeeAuto by write_keep_inst_tac
  SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.Have52BitPAExt SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_PAMax SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto <;>
  first | exact LocAlg.regmap_set_comm _ (by decide) _ _ | exact (LocAlg.regmap_set_comm _ (by
    decide) _ _).symm
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize SeeKeep SeeAuto by write_keep_inst_tac
  SeeKeep SeeAuto <;>
  first | exact LocAlg.regmap_set_comm _ (by decide) _ _ | exact (LocAlg.regmap_set_comm _ (by
    decide) _ _).symm
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled SeeKeep SeeAuto by write_keep_inst_tac SeeKeep
  SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled SeeKeep SeeAuto by write_keep_inst_tac SeeKeep
  SeeAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults SeeKeep SeeAuto by write_keep_inst_tac SeeKeep
  SeeAuto <;>
  first | exact LocAlg.regmap_set_comm _ (by decide) _ _ | exact (LocAlg.regmap_set_comm _ (by
    decide) _ _).symm
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions SeeKeep SeeAuto by write_keep_inst_tac
  SeeKeep SeeAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint SeeKeep SeeAuto by write_keep_inst_tac
  SeeKeep SeeAuto
#prop_gen ArmFull.Functions.CurrentSecurityState SeeKeep SeeAuto by write_keep_inst_tac SeeKeep
  SeeAuto
#prop_gen ArmFull.Functions.AlignmentEnforced SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto
#prop_gen ArmFull.Functions.BigEndian SeeKeep SeeAuto by write_keep_inst_tac SeeKeep SeeAuto

/-- The translation configuration does not read `SEE`. -/
theorem cfgAt_See (s : State) (see : Int) (va : BitVec 64) :
    cfgAt (W Register.SEE see s) va = cfgAt s va := by
  unfold cfgAt
  simp only [CycleAddress.runVal_write ((SeeKeep.iff _).1
    (SeeAuto.ArmFull.Functions.TranslationRegime _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.EL2Enabled _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.HaveRME _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_GetS1TTWParams
      _ _ _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1E0POEnabled _
      _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _
      _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1
      (SeeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.Have52BitPAExt _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_PAMax _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1
      (SeeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled
      _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled
      _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_BlocknTFaults _
      _)),
    show Register.__tlb_enabled.get (W Register.SEE see s).regs = Register.__tlb_enabled.get s.regs
      from rfl,
    show Register.TCR_EL1.get (W Register.SEE see s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W Register.SEE see s).regs = Register.TCR_EL2.get s.regs from rfl]

/-- A data or fetch access stays in translation scope across a `SEE` write. -/
theorem inScope_See {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (see : Int)
    (hs : InScope s va acc c) : InScope (W Register.SEE see s) va acc c := by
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
  · simpa only [cfgAt_See] using hs.cfg
  · simpa only [CycleAddress.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
  · simpa only [CycleAddress.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
  · simpa only [CycleAddress.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
      CycleAddress.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
      show Register.MDSCR_EL1.get (W Register.SEE see s).regs = Register.MDSCR_EL1.get s.regs
        from rfl] using hs.debugQuiet

/-- The debug/profiling-off premise survives a `SEE` write. -/
theorem off_See {s : State} (see : Int) (h : Debug.Off s) : Debug.Off (W Register.SEE see s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.noHalt.edscr
  exact ⟨h.mdscr, ⟨⟨word, CycleAddress.answers_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.EDSCR_read _)) s see edscr, hde, tda, status⟩,
    CycleAddress.answers_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.EDECCR_read _)) s see
      h.noHalt.edeccr,
    h.noHalt.edecr⟩,
    CycleAddress.answers_write ((SeeKeep.iff _).1
      (SeeAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s see h.speOff,
    h.speIdle,
    CycleAddress.answers_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.BranchRecordAllowed _))
      s see h.brbeOff⟩

/-- The memory premises survive a `SEE` write. -/
theorem memPremises_See {s : State} (see : Int) (h : Mem.Store.MemPremises s) :
    Mem.Store.MemPremises (W Register.SEE see s) :=
  ⟨h.lse2, h.noMTE2, by
    simpa only [CycleAddress.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AlignmentEnforced _))] using h.noAlignCheck⟩

/-- The endianness answer does not read `SEE`. -/
theorem bigEndian_See (s : State) (see : Int) (kind : AccessType) :
    runVal (BigEndian kind) (W Register.SEE see s) = runVal (BigEndian kind) s :=
  CycleAddress.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.BigEndian _)) see s

/-! ## The decode-prefix state -/

/-- The decode-prefix state a form's execute body starts from. -/
private theorem decodePrefix_frame (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs ∧ (BtiStep.bumpsState ks s).mem = s.mem ∧
    (BtiStep.bumpsState ks s).tags = s.tags ∧ (BtiStep.bumpsState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih => exact ih _

private theorem decodePrefix_same (see : Int) (ks : List Nat) (s : State) :
    Same (W Register.SEE see s)
      (BtiStep.bumpsState ks {s with regs := Register.SEE.set see s.regs}) := by
  obtain ⟨r, m, g, e⟩ := decodePrefix_frame ks {s with regs := Register.SEE.set see s.regs}
  exact ⟨r, m, g, e⟩

private theorem answers_same {α : Type} {q : SailM α} {s t : State} {v : α}
    (h : Debug.Answers q s v) (same : Same s t) : Debug.Answers q t v := by
  intro u hu
  obtain ⟨r1, m1, g1, e1⟩ := same
  obtain ⟨r2, m2, g2, e2⟩ := hu
  exact h u ⟨r2.trans r1, m2.trans m1, g2.trans g1, e2.trans e1⟩

/-- Translation scope at the decode-prefix state. -/
theorem inScope_decodePrefix {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (see : Int) (ks : List Nat) (hs : InScope s va acc c) :
    InScope (BtiStep.bumpsState ks {s with regs := Register.SEE.set see s.regs}) va acc c := by
  obtain ⟨r, m, -, -⟩ := decodePrefix_same see ks s
  exact Proof.inScope_same_regs_mem (inScope_See see hs) r m

/-- The debug/profiling-off premise at the decode-prefix state. -/
theorem off_decodePrefix {s : State} (see : Int) (ks : List Nat) (h : Debug.Off s) :
    Debug.Off (BtiStep.bumpsState ks {s with regs := Register.SEE.set see s.regs}) := by
  have same := decodePrefix_same see ks s
  have base := off_See see h
  obtain ⟨word, edscr, hde, tda, status⟩ := base.noHalt.edscr
  have r := same.1
  exact ⟨by rw [r]; exact base.mdscr,
    ⟨⟨word, answers_same edscr same, hde, tda, status⟩, answers_same base.noHalt.edeccr same,
      by rw [r]; exact base.noHalt.edecr⟩,
    answers_same base.speOff same, by rw [r]; exact base.speIdle,
    by rw [r]; exact answers_same base.brbeOff same⟩

/-- The memory premises at the decode-prefix state. -/
theorem memPremises_decodePrefix {s : State} (see : Int) (ks : List Nat)
    (el0 : s.regs.PSTATE.EL = 0#2) (h : Mem.Store.MemPremises s) :
    Mem.Store.MemPremises (BtiStep.bumpsState ks {s with regs := Register.SEE.set see s.regs}) := by
  have base := memPremises_See see h
  obtain ⟨r, -, -, -⟩ := decodePrefix_same see ks s
  refine ⟨by rw [r]; exact base.lse2, by rw [r]; exact base.noMTE2, ?_⟩
  exact (Mem.Store.runVal_regs (Mem.Store.alignmentEnforced_det (W Register.SEE see s) el0) r).trans
    base.noAlignCheck



end IsaWitness.Std.UserView.SeeScope
