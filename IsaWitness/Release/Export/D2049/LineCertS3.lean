/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LineCert.Init
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.LtbCt0Entry
public import IsaWitness.Release.Export.LtbCt0View
public import IsaWitness.Release.Export.LtbCt0Scope
public import IsaWitness.Release.Export.CT0WitnessFacts
public import IsaWitness.Release.Export.LineCert.Progress
public import IsaWitness.Release.Export.LineCert.Ldp
/-!
# `Release.Export.D2049.LineCertS3`: joint witnesses (D2189) for the S3-level LineCert exports

The instance is lessThanBit's CT0 witness entry `LtbCt0Witness.stK true` (PC `0x80`, the card's
words `LtbWitness.cardWord` in the code page), the closed model (`SveV1Closed`: `I0`, `hI0`,
`MissingSysValid` and every fact class) and the full inventory. The entry premises are the
landed CT0 entry facts (`chip`, `maintained`, `entryRun`, `cfgScope`, `emu`, `userP`, `cfg0_stK`,
`codeByte_stK`); word 0's static facts are decided. `WithS3Facts` is the fact-class conjunction
every S3-level export's joint type carries (the class binders the D2189 generator keeps).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.LtbCt0Witness (stK regsK)
open IsaWitness.Release.Export.SveV1Closed
open IsaWitness.Release.Export.LineCert (siteReg siteRet siteBl siteLdp LdpView Ready)
namespace IsaWitness.Release.Export.D2049.LineCertS3
set_option autoImplicit false

/-- The fact classes of an S3-level LineCert section, right-nested with the rest `P` last (the
shape of the D2189 generated joint type). -/
abbrev WithS3Facts {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V] (P : Prop) : Prop :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
  IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧
  IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
  IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
  IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
  IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
  IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI) ∧
  IsaWitness.Cycle.Proof.S3V2Top.Leaves ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts ∧
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ∧
  IsaWitness.ModelIface.Step.UserEndFrame.Facts ∧
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧ P

/-- The closed model gives every fact class at `I0`. -/
private theorem withS3Facts {P : Prop} (h : P) :
    @WithS3Facts _ _ I0 hI0 missingSysValid P :=
  ⟨modelFacts_Kit_Memory_Security, arch_ArchFacts_Translate, arch_ArchFacts_Translate_PropsWalk,
    arch_ArchFacts_Fetch_FetchWord, step_S3ExecSet, step_S3ExecChain, step_S3MemHelpers,
    arch_S3Fetch, modelFacts_Add_PairReads, arch_ArchFacts_Translate_L2_TopAddr,
    arch_ArchFacts_Translate_L2_TopFull, arch_ArchFacts_Translate_L2_TopFrame,
    arch_ArchFacts_Translate_WpDet, arch_ArchFacts_Translate_L2_Loop,
    arch_ArchFacts_Translate_L2_Pre, arch_ArchFacts_Translate_L2_AFDB,
    arch_ArchFacts_Translate_L2_Igp, arch_ArchFacts_Translate_L2_S1Top,
    arch_ArchFacts_Translate_L2_Tail, arch_ArchFacts_Fetch_FetchTransport,
    arch_ArchFacts_Fetch_FetchControl, s3V2Top_Facts, s3V2Top_Leaves,
    arch_ArchFacts_Exception_RestoreAlg, arch_ArchFacts_Exception_RestoreCompose,
    arch_ArchFacts_Exception_RestoreComposeMono, modelFacts_Model_EndOfDecode,
    arch_ArchFacts_Debug_Off_Pmu, step_UserEndFrame, modelFacts_Model_LocFrame_Restore, h⟩

/-- The entry state. -/
noncomputable abbrev s0 : State := stK true

/-- The card's code byte `i` of word 0 (the code page at `0x80`). -/
abbrev cb (i : Nat) : BitVec 8 := IsaWitness.Release.Export.LtbWitness.pageByte (0x80 + i)

theorem seeReset_s0 : seeReset s0 = s0 := LtbCt0Witness.seeReset_stK true

theorem pc_s0 : s0.regs._PC = 0x80#64 := LtbCt0Witness.pc

theorem word0 : CodeFetchView.codeWord (cb 0) (cb 1) (cb 2) (cb 3) =
    IsaWitness.Release.Export.LtbWitness.cardWord 0 := by decide +kernel

theorem codeAt0 : CodeFetchView.CodeAtPC s0 s0.regs._PC (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [pc_s0]
  unfold CodeFetchView.CodeAtPC
  have h := fun i (h0 : 0x80 ≤ i) (hi : i < 0x180) => LtbCt0Witness.codeByte_stK true i h0 hi
  have e1 : (0x80#64 : BitVec 64) + 1 = BitVec.ofNat 64 0x81 := by decide
  have e2 : (0x80#64 : BitVec 64) + 2 = BitVec.ofNat 64 0x82 := by decide
  have e3 : (0x80#64 : BitVec 64) + 3 = BitVec.ofNat 64 0x83 := by decide
  rw [e1, e2, e3]
  exact ⟨(h 0x80 (by omega) (by omega)).1, (h 0x81 (by omega) (by omega)).1,
    (h 0x82 (by omega) (by omega)).1, (h 0x83 (by omega) (by omega)).1,
    (h 0x80 (by omega) (by omega)).2, (h 0x81 (by omega) (by omega)).2,
    (h 0x82 (by omega) (by omega)).2, (h 0x83 (by omega) (by omega)).2⟩

theorem static0 :
    (match classifyForm (IsaWitness.Release.Export.LtbWitness.cardWord 0) with
      | some k => (IsaWitness.Release.Export.L6Retry.fullInventory k).isSome | none => false)
      = true ∧
    LdxpOverlap128Word (IsaWitness.Release.Export.LtbWitness.cardWord 0) = false ∧
    ImpDefSysWord (IsaWitness.Release.Export.LtbWitness.cardWord 0) = false ∧
    EsbWord (IsaWitness.Release.Export.LtbWitness.cardWord 0) = false ∧
    WordOK357S (IsaWitness.Release.Export.LtbWitness.cardWord 0) ∧
    (classifyForm (IsaWitness.Release.Export.LtbWitness.cardWord 0)).all (fun f0 =>
      (classifyFormAbove f0.seeIndex (IsaWitness.Release.Export.LtbWitness.cardWord 0)).all
        fun f => (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, fun e => ?_, fun e => ?_⟩,
    by decide +kernel⟩
  · have h : (IsaWitness.Release.Export.LtbWitness.cardWord 0 &&& 0xfff00000#32 ==
      0xd5300000#32) = false := by decide +kernel
    rw [e] at h; simp at h
  · have h : (IsaWitness.Release.Export.LtbWitness.cardWord 0 &&& 0xfff00000#32 ==
      0xd5100000#32) = false := by decide +kernel
    rw [e] at h; simp at h

/-- Word 0's `NextWordFacts` at the entry, over the full inventory. -/
theorem next0 : NextWordFacts IsaWitness.Release.Export.L6Retry.fullInventory (seeReset s0)
    (cb 0) (cb 1) (cb 2) (cb 3) := by
  rw [seeReset_s0]
  obtain ⟨hc, hl, hi, he, h3, hr⟩ := static0
  rw [← word0] at hc hl hi he h3 hr
  refine ⟨LtbCt0Witness.cfg0_stK true, by rw [pc_s0]; decide, codeAt0, ?_, hl, hi, he, h3, ?_⟩
  · revert hc
    cases classifyForm (CodeFetchView.codeWord (cb 0) (cb 1) (cb 2) (cb 3)) with
    | none => intro h; cases h
    | some k => intro h; exact ⟨k, rfl, h⟩
  · intro f0 f h0 h1
    rw [h0] at hr
    simp only [Option.all_some, h1] at hr
    exact hr

theorem ls64_s0 : featureAt (seeReset s0).regs .FEAT_LS64 = false := by
  rw [seeReset_s0]; decide +kernel

theorem btype_s0 : (seeReset s0).regs.PSTATE.BTYPE = 0#2 := by
  rw [seeReset_s0]; decide +kernel

theorem btn_s0 : Register.BTypeNext.get (seeReset s0).regs = 0#2 := by
  rw [seeReset_s0]; decide +kernel

theorem chip_s0 : ChipPremises (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.chip true
theorem os_s0 : OsMaintainedPremises (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.maintained true
theorem run_s0 : EntryRun (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.entryRun true
theorem cfgScope_s0 : CfgScope (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.cfgScope true
theorem emu_s0 : ModelEmulatorOff (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.emu true
theorem userP_s0 : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s0) := by
  rw [seeReset_s0]; exact LtbCt0Witness.userP true

/-- **D2189 joint witness of `LineCert.lineInit`** at `stK true`. -/
theorem w_lineInit : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (Regs : Nat → Vector (BitVec 64) 31 → Prop) (s : State)
      (e0 e1 e2 e3 : BitVec 8),
      ChipPremises (seeReset s) ∧ OsMaintainedPremises (seeReset s) ∧ EntryRun (seeReset s) ∧
      CfgScope (seeReset s) ∧ ModelEmulatorOff (seeReset s) ∧
      IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s) ∧
      (featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none) ∧
      (∀ (f : Form) (w : FormWitness f), inv f = some w →
        IsaWitness.Release.Export.L6Retry.fullInventory f = some w) ∧
      CodeFetchView.codeWord e0 e1 e2 e3 = words 0 ∧ NextWordFacts inv (seeReset s) e0 e1 e2 e3 ∧
      (∀ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
        Start real inv s c acc (words 0) sF → Site 0 (seeReset s)) ∧
      (seeReset s).regs.PSTATE.BTYPE = 0#2 ∧
      Register.BTypeNext.get (seeReset s).regs = 0#2 ∧ Regs 0 s.regs.gpr) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨IsaWitness.Release.Export.L6Retry.fullInventory,
      IsaWitness.Release.Export.LtbWitness.cardWord,
      fun _ _ => True, fun _ _ => True, s0, cb 0, cb 1, cb 2, cb 3,
      chip_s0, os_s0, run_s0, cfgScope_s0, emu_s0, userP_s0,
      fun h => absurd h (by rw [ls64_s0]; decide), fun _ _ h => h, word0, next0,
      fun _ _ _ _ => trivial, btype_s0, btn_s0, trivial⟩⟩

/-- **D2189 joint witness of `LineCert.readyInit`** at `stK true`. -/
theorem w_readyInit : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (s : State)
      (e0 e1 e2 e3 : BitVec 8),
      ChipPremises (seeReset s) ∧ OsMaintainedPremises (seeReset s) ∧ EntryRun (seeReset s) ∧
      CfgScope (seeReset s) ∧ ModelEmulatorOff (seeReset s) ∧
      IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s) ∧
      (featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none) ∧
      (∀ (f : Form) (w : FormWitness f), inv f = some w →
        IsaWitness.Release.Export.L6Retry.fullInventory f = some w) ∧
      CodeFetchView.codeWord e0 e1 e2 e3 = words 0 ∧ NextWordFacts inv (seeReset s) e0 e1 e2 e3 ∧
      (∀ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
        Start real inv s c acc (words 0) sF → Site 0 (seeReset s)) ∧
      (seeReset s).regs.PSTATE.BTYPE = 0#2 ∧
      Register.BTypeNext.get (seeReset s).regs = 0#2) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨IsaWitness.Release.Export.L6Retry.fullInventory,
      IsaWitness.Release.Export.LtbWitness.cardWord,
      fun _ _ => True, s0, cb 0, cb 1, cb 2, cb 3,
      chip_s0, os_s0, run_s0, cfgScope_s0, emu_s0, userP_s0,
      fun h => absurd h (by rw [ls64_s0]; decide), fun _ _ h => h, word0, next0,
      fun _ _ _ _ => trivial, btype_s0, btn_s0⟩⟩


/-! ## Piece 2: the cycle-free S3 exports at `stK true` -/

/-- `WithS3Facts` without `S3V2Top.Facts` (sections that do not name the inventory). -/
abbrev WithS3FactsB (P : Prop) : Prop :=
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
  IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧
  IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
  IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
  IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
  IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
  IsaWitness.Cycle.Proof.S3V2Top.Leaves ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts ∧
  IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ∧
  IsaWitness.ModelIface.Step.UserEndFrame.Facts ∧
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧ P

/-- The fact classes of the per-word arm sections (`armRet`, `armBl`). -/
abbrev WithArmFacts (P : Prop) : Prop :=
  IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
  IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
  IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧
  IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
  IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
  IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
  IsaWitness.ModelIface.Step.S3Undef.Facts ∧
  IsaWitness.ModelIface.Arch.S3ProfileOff.Facts ∧
  IsaWitness.ModelIface.Step.StepFacts ∧ P

private theorem withS3FactsB {P : Prop} (h : P) : WithS3FactsB P :=
  ⟨modelFacts_Kit_Memory_Security, arch_ArchFacts_Translate, arch_ArchFacts_Translate_PropsWalk,
    arch_ArchFacts_Fetch_FetchWord, step_S3ExecSet, step_S3ExecChain, step_S3MemHelpers,
    arch_S3Fetch, modelFacts_Add_PairReads, arch_ArchFacts_Translate_L2_TopAddr,
    arch_ArchFacts_Translate_L2_TopFull, arch_ArchFacts_Translate_L2_TopFrame,
    arch_ArchFacts_Translate_WpDet, arch_ArchFacts_Translate_L2_Loop,
    arch_ArchFacts_Translate_L2_Pre, arch_ArchFacts_Translate_L2_AFDB,
    arch_ArchFacts_Translate_L2_Igp, arch_ArchFacts_Translate_L2_S1Top,
    arch_ArchFacts_Translate_L2_Tail, arch_ArchFacts_Fetch_FetchTransport,
    arch_ArchFacts_Fetch_FetchControl, s3V2Top_Leaves,
    arch_ArchFacts_Exception_RestoreAlg, arch_ArchFacts_Exception_RestoreCompose,
    arch_ArchFacts_Exception_RestoreComposeMono, modelFacts_Model_EndOfDecode,
    arch_ArchFacts_Debug_Off_Pmu, step_UserEndFrame, modelFacts_Model_LocFrame_Restore, h⟩

private theorem withArmFacts {P : Prop} (h : P) : WithArmFacts P :=
  ⟨arch_S3Fetch, modelFacts_Kit_Memory_Security, arch_ArchFacts_Translate,
    arch_ArchFacts_Translate_PropsWalk, arch_ArchFacts_Fetch_FetchWord, step_S3ExecSet,
    step_S3ExecChain, step_S3MemHelpers, modelFacts_Add_PairReads, step_S3Undef,
    arch_S3ProfileOff, step_StepFacts, h⟩

/-- Word 0's fields: `LDP x8, x11, [x1, #8]`. -/
abbrev x0F : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩

/-- The `RET` (X30) word. -/
abbrev retW : BitVec 32 := 0xd65f03c0#32

/-- A `BL` word (`BL +4`). -/
abbrev blW : BitVec 32 := IsaWitness.Forms.Impl.Forms.Branch.BL.encode 1#26

theorem x30_s0 : ((seeReset s0).regs.gpr[30]).toNat < 2 ^ 55 := by
  rw [seeReset_s0]; decide +kernel

theorem va0 : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn (seeReset s0).regs +
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F = 0x48#64 := by
  rw [seeReset_s0]; decide +kernel

/-- Word 0's 16 bytes at `stK true` (VA `0x48`): all zero. -/
theorem view0 : LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x0F.Rn (seeReset s0).regs +
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x0F) 0 0 (seeReset s0) := by
  rw [va0, seeReset_s0]
  have key : ∀ i < 16, (0x48#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x48 + i) := by
    decide
  have hb : ∀ i < 16, LtbCt0Witness.secByte true (0x48 + i) =
      (IsaWitness.Release.Export.SvebM1b.pair16 0 0).extractLsb' (8 * i) 8 := by decide +kernel
  refine ⟨LtbCt0Witness.readDescDisjoint_stK true, fun i hi => ?_, fun i hi => ?_, by decide⟩
  · rw [key i hi, LtbCt0Witness.readByte_stK true _ (by omega), hb i hi]
  · rw [key i hi]; exact LtbCt0Witness.normalLeaf_stK true _ (by omega)

theorem hout1 : ¬ IsaWitness.Release.Export.SvebM1b.InLine 0x80#64 1 0#64 := by
  rintro ⟨k, hk, h⟩
  obtain rfl : k = 0 := by omega
  revert h; decide

open IsaWitness.Release.Export.CT0WitnessFacts in
/-- `s4_fetchInstr_stmt`, from the bundled CT0 witness facts. -/
theorem s4F : IsaWitness.Std.Cycle.s4_fetchInstr_stmt :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
open IsaWitness.Release.Export.CT0WitnessFacts in
/-- `CfgAtControlLocal`, from the bundled CT0 witness facts. -/
theorem cclF : IsaWitness.Std.ArchFacts.CfgAtControlLocal :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

section Closed
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts

/-- `S3HypFullG` at the entry (the real-free half of `start_of_entry`). -/
private theorem hyp0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.L6Retry.fullInventory (seeReset s0) c acc := by
  have N := next0
  obtain ⟨c, acc, hacc, hIn, hoa⟩ := N.hcfg
  have hpa := IsaWitness.Release.Export.WordRunOfCode.hpa_of_oa (u := seeReset s0) hoa
  obtain ⟨hW, -, tr, res⟩ := IsaWitness.Release.Export.WordRunOfCode.wordRun_of_code
    (canon := IsaWitness.Release.Export.L6Retry.fullInventory) hacc hIn os_s0.memCfg N.hal hpa
    N.hcode N.hcls N.hldxp N.himp N.hesb N.h357 (fun h => absurd h (by rw [ls64_s0]; decide))
    (fun _ _ h => h)
  have run := run_s0
  exact ⟨c, acc, IsaWitness.Cycle.Proof.L6.l1CycleStart357S_toS3HypFullG
    ⟨chip_s0, os_s0, hW, ⟨run.el0, run.aarch64, run.seeClean, run.noTx, hacc, tr, res,
      run.hnoReset, run.hnoIllegal⟩⟩⟩

private theorem hypI0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
      IsaWitness.Release.Export.L6Retry.fullInventory (seeReset s0) c acc := by
  rw [IsaWitness.Release.Export.SvebM1b.canon_eq_full I0 hI0]; exact hyp0

private theorem sr0 (w : BitVec 32) : siteReg w (seeReset s0) := by
  obtain ⟨c, acc, H⟩ := hyp0
  exact LineCert.siteReg_of (inv := IsaWitness.Release.Export.L6Retry.fullInventory)
    s4F w H btype_s0

private theorem sl0 : siteLdp (IsaWitness.Release.Export.LtbWitness.cardWord 0) x0F 0 0
    (seeReset s0) := by
  obtain ⟨c, acc, H⟩ := hyp0
  exact LineCert.siteLdp_of_view (inv := IsaWitness.Release.Export.L6Retry.fullInventory)
    cclF s4F x0F 0 0 _ H
    btype_s0 view0

private theorem ready0 {real : Type} [SailReal real] [SailReal.Laws real] :
    Ready I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.LtbWitness.cardWord (fun _ _ => True) 0 (seeReset s0) :=
  LineCert.readyInit I0 hI0 _ _ _ s0 chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0 userP_s0
    (fun h => absurd h (by rw [ls64_s0]; decide)) (fun _ _ h => h) word0 next0
    (fun _ _ _ _ => trivial) btype_s0 btn_s0

private theorem harm0 {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k, k < 1 → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
        IsaWitness.Release.Export.L6Retry.fullInventory u c0 acc →
      siteLdp (IsaWitness.Release.Export.LtbWitness.cardWord 0) x0F 0 0 u →
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.L6Retry.fullInventory u
        (IsaWitness.Release.Export.LtbWitness.cardWord k) := by
  intro k hk u c0 acc H hs
  obtain rfl : k = 0 := by omega
  exact LineCert.armLdp I0 hI0 _ s4F H _ (by decide +kernel) x0F
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) 0 0 hs

end Closed

/-- **D2189 joint witness of `LineCert.start_of_ready`**: `Ready 0` at `stK true`. -/
theorem w_start_of_ready : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (k : Nat) (s : State),
      Ready I hI (real := real) inv words Site k (seeReset s)) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨_, _, _, 0, s0, ready0⟩⟩

/-- **D2189 joint witness of `LineCert.ready_of_start`**: the entry `Start` at `stK true`. -/
theorem w_ready_of_start : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop) (k : Nat) (t : State) (c : Translate.Cfg)
      (acc : AccessDescriptor) (sF : State) (e0 e1 e2 e3 : BitVec 8),
      Start real inv t c acc (CodeFetchView.codeWord e0 e1 e2 e3) sF ∧
      CodeFetchView.codeWord e0 e1 e2 e3 = words k ∧ NextWordFacts inv (seeReset t) e0 e1 e2 e3 ∧
      Site k (seeReset t) ∧ Register.BTypeNext.get (seeReset t).regs = 0#2 ∧
      (seeReset t).regs.PSTATE.BTYPE = 0#2) :=
  fun {real} _ _ =>
    let ⟨c, acc, sF, B⟩ := start_of_entry (real := real) chip_s0 os_s0 run_s0 cfgScope_s0 emu_s0
      userP_s0 next0 (fun h => absurd h (by rw [ls64_s0]; decide)) (fun _ _ h => h)
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
      ⟨IsaWitness.Release.Export.L6Retry.fullInventory,
        IsaWitness.Release.Export.LtbWitness.cardWord, fun _ _ => True, 0, s0, c, acc, sF,
        cb 0, cb 1, cb 2, cb 3, B, word0, next0, trivial, btn_s0, btype_s0⟩⟩

/-- **D2189 joint witness of `LineCert.siteReg_of`**: `S3HypFullG` at `stK true`. -/
theorem w_siteReg_of : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3FactsB (∃ (inv : InventoryWitnesses), IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      ∃ (canon : InventoryWitnesses) (u : State) (c : Translate.Cfg) (acc : AccessDescriptor)
        (_w : BitVec 32), S3HypFullG canon inv u c acc ∧ u.regs.PSTATE.BTYPE = 0#2) :=
  let ⟨c, acc, H⟩ := hyp0
  ⟨modelFacts_ForArch, withS3FactsB ⟨_, s4F, _, _, c, acc,
    IsaWitness.Release.Export.LtbWitness.cardWord 0, H, btype_s0⟩⟩

/-- **D2189 joint witness of `LineCert.siteLdp_of_view`**: word 0's view at `stK true`. -/
theorem w_siteLdp_of_view : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3FactsB (IsaWitness.ModelIface.Step.S3Undef.Facts ∧
      IsaWitness.ModelIface.Arch.S3ProfileOff.Facts ∧ IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (inv : InventoryWitnesses), IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧
      IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      ∃ (canon : InventoryWitnesses) (u : State) (c : Translate.Cfg) (acc : AccessDescriptor)
        (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
        (_w : BitVec 32), S3HypFullG canon inv u c acc ∧ u.regs.PSTATE.BTYPE = 0#2 ∧
        LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn u.regs +
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x) lo hi u) :=
  let ⟨c, acc, H⟩ := hyp0
  ⟨modelFacts_ForArch, withS3FactsB ⟨step_S3Undef, arch_S3ProfileOff, step_StepFacts, _,
    cclF, s4F, _, _, c, acc,
    x0F, 0, 0, IsaWitness.Release.Export.LtbWitness.cardWord 0, H, btype_s0, view0⟩⟩

/-- **D2189 joint witness of `LineCert.armLdp`**: word 0 at `stK true`. -/
theorem w_armLdp : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Step.S3Undef.Facts ∧
      IsaWitness.ModelIface.Arch.S3ProfileOff.Facts ∧ IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (inv : InventoryWitnesses), IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      ∃ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
        S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧
        ∃ (w : BitVec 32),
          classifyForm w = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form ∧
        ∃ (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields),
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w ∧ x.sf = 1#1 ∧
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false ∧ x.Rn.toNat ≠ 31 ∧
          ∃ (lo hi : BitVec 64), siteLdp w x lo hi u) :=
  fun {_} _ _ =>
    let ⟨c, acc, H⟩ := hypI0
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts ⟨step_S3Undef,
      arch_S3ProfileOff, step_StepFacts, _, s4F, _, c, acc, H,
      IsaWitness.Release.Export.LtbWitness.cardWord 0, by decide +kernel, x0F, by decide +kernel,
      by decide, by decide +kernel, by decide, 0, 0, sl0⟩⟩

/-- **D2189 joint witness of `LineCert.armRet`**: a `RET` site at `stK true`. -/
theorem w_armRet : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithArmFacts (∃ (inv : InventoryWitnesses) (u : State) (c0 : Translate.Cfg)
      (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧
      ∃ (w : BitVec 32), classifyForm w = some IsaWitness.Forms.Impl.Forms.Branch.RET.form ∧
      ∃ (x : IsaWitness.Forms.Impl.Forms.Branch.RET.Fields),
        IsaWitness.Forms.Impl.Forms.Branch.RET.encode x = w ∧ siteRet w u) :=
  fun {_} _ _ =>
    let ⟨c, acc, H⟩ := hypI0
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withArmFacts ⟨_, _, c, acc, H, retW,
      by decide +kernel, ⟨30#5⟩, by decide,
      ⟨fun s1 h s' hs => sr0 retW _ s1 h s' hs, x30_s0⟩⟩⟩

/-- **D2189 joint witness of `LineCert.armBl`**: a `BL` site at `stK true`. -/
theorem w_armBl : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithArmFacts (∃ (inv : InventoryWitnesses),
      IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
      ∃ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧
      ∃ (w : BitVec 32), classifyForm w = some IsaWitness.Forms.Impl.Forms.Branch.BL.form ∧
      ∃ (x : BitVec 26), IsaWitness.Forms.Impl.Forms.Branch.BL.encode x = w ∧ siteBl w u) :=
  fun {_} _ _ =>
    let ⟨c, acc, H⟩ := hypI0
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withArmFacts ⟨_,
      modelFacts_Model_LocFrame_Restore, _, c, acc, s4F, H, blW,
      by decide +kernel, 1#26, rfl, fun s1 h s' hs => sr0 blW _ s1 h s' hs⟩⟩

/-- **D2189 joint witness of `LineCert.progress`**: the one-word line of word 0 (an `LDP`) at
`0x80` with exit `0`, its site `siteLdp` (the arm `armLdp`). -/
theorem w_progress : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (inv : InventoryWitnesses),
    IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧ IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧
    ∃ (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts ∧
    IsaWitness.Cycle.Proof.S3V2Top.Leaves ∧
    IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI) ∧
    ∃ (words : Nat → BitVec 32) (n : Nat) (Site : Nat → State → Prop)
      (_Regs : Nat → Vector (BitVec 64) 31 → Prop) (base ret : BitVec 64) (_Fin : State → Prop),
      ¬ IsaWitness.Release.Export.SvebM1b.InLine base n ret ∧
      (∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
        S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
        IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv u (words k)) ∧
      (∀ k, k < n → IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words k) = true) :=
  fun {_} _ _ => ⟨_, _, I0, hI0, IsaWitness.Release.Export.L6Retry.fullInventory,
    arch_S3Interrupt, step_S3SyncEnd, missingSysValid, modelFacts_ForArch, arch_S3Fetch,
    modelFacts_Add_PairReads, arch_ArchFacts_Exception_RestoreAlg,
    arch_ArchFacts_Exception_RestoreCompose, arch_ArchFacts_Exception_RestoreComposeMono,
    s3V2Top_Leaves, s3V2Top_Facts, IsaWitness.Release.Export.LtbWitness.cardWord, 1,
    fun _ u => siteLdp (IsaWitness.Release.Export.LtbWitness.cardWord 0) x0F 0 0 u,
    fun _ _ => True, 0x80#64, 0#64, fun _ => True, hout1, harm0,
    fun k hk => by obtain rfl : k = 0 := (by omega); decide +kernel⟩

end IsaWitness.Release.Export.D2049.LineCertS3
