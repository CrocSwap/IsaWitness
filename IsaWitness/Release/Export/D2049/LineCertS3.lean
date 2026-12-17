/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LineCert.Init
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.LtbCt0Entry
public import IsaWitness.Release.Export.LtbCt0View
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

end IsaWitness.Release.Export.D2049.LineCertS3
