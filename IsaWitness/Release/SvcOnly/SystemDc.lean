/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.SystemTrap
public import IsaWitness.Release.Export.SysInstrProjection
public import IsaWitness.Cycle.Export.S3SysCallsSub
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.SysWide
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Cycle.Export.UserCallBacking
public import IsaWitness.Cycle.Export.S3
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
public import IsaWitness.ModelIface.Arch.Export.UserEntryFlags

@[expose] public section
open IsaWitness.Release.Export.Proof.Effects (TakenRegs)

open IsaWitness.Release
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.ModelIface.Step.S3Zva IsaWitness.Cycle.Proof.S3V2.DcClosed
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry IsaWitness.Release.Instruction.Syndrome

open IsaWitness.Release.Instruction.Lanes
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Cycle.Proof.S3V2.SysCalls
namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxHeartbeats 800000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

private theorem reachInv : S3V2F.reachExec_execInv fullInventory :=
  IsaWitness.Cycle.Proof.S3V2Top.Facts.reachExec_execInv

private theorem kit : DcKit fullInventory := IsaWitness.Export.S3Dc.dcKit reachInv
attribute [local instance] kit

private theorem zeroTranslate {W : Footprint} {x : State} (ram : DataMemoryBacked x)
    (Iw E : State → Prop) : DcZeroTrContract W x Iw E := by
  intro acc va size u hu desc
  obtain ⟨c, scope, _⟩ := dcZero_scope_backed (canon := fullInventory) ram hu va acc desc
  have out := dcTranslateOutcome_cache (canon := fullInventory) hu scope size
  refine ⟨out.1, ?_⟩
  obtain ⟨ad, t, run, _⟩ :=
    IsaWitness.ModelIface.Arch.S3DcTranslate.Facts.translateAddress_cache scope size
  rw [run]
  intro _ _ h
  cases h

theorem zvaStep {W : Footprint} {x : State} {Iw : State → Prop}
    (ram : DataMemoryBacked x) (mte : featureAt x.regs .FEAT_MTE2 = false)
    (block : ∀ v, ExecInvW W x v → ZeroBlockWellFormed v.regs)
    (trap : Trap024OK W x NonSvcExit)
    (el a : BitVec 2) (b : BitVec 3) (c : BitVec 4) (e : BitVec 3) (d : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W x Iw NonSvcExit (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el a b c e d t) := by
  intro u hu
  refine IsaWitness.ModelIface.Step.Export.S3Zva.facts.zva_leaf ram mte block ?_
    (fun v target hv route => trap v target 24 hv (.inr rfl) route) (zeroTranslate ram Iw NonSvcExit)
    (zvaStoreFrame_of_gapCtx_backed (canon := fullInventory) ram block) el a b c e d t ht u hu
  intro v va fault before hv shape data regs _ _
  obtain ⟨final, run, result⟩ :=
    read_terminal hv.1.1 data before regs va fault before shape rfl rfl
  exact ⟨final, run, readTerminal_nonSvc result⟩

private theorem cacheTranslate {W : Footprint} {x : State} (ram : DataMemoryBacked x)
    (Iw E : State → Prop) : DcTrContract W x Iw E := by
  constructor <;> intro cr va size u hu
  all_goals
    have h := hu.1.1.1
    have user := h.1.user
    have pair := IsaWitness.ModelIface.Arch.S3DcTranslate.Facts.dcConstruct_run cr
      user.el0 user.noAArch32Above user.aa64el0 user.securityEncoding user.aarch64
      h.2.1 h.2.2.1 h.2.2.2
  · obtain ⟨⟨acc, t, run, hr, hm, ht, hel, hns, hk, hp⟩, _⟩ := pair
    have inv := kit.execInvW_same hr hm ht hu
    obtain ⟨c, scope⟩ := dcScope_of_fields_backed (canon := fullInventory)
      ram inv va acc hel hns hk hp
    refine ⟨(dcTranslateOutcome_bind (canon := fullInventory) hu size run hr hm ht scope).1, ?_⟩
    obtain ⟨ad, v, ok, _⟩ :=
      IsaWitness.ModelIface.Arch.S3DcTranslate.Facts.translateAddress_cache scope size
    simp only [Bind.bind, EStateM.bind, run, ok]
    intro _ _ bad
    cases bad
  · obtain ⟨_, ⟨acc, t, run, hr, hm, ht, hel, hns, hk, hp⟩⟩ := pair
    have inv := kit.execInvW_same hr hm ht hu
    obtain ⟨c, scope⟩ := dcScope_of_fields_backed (canon := fullInventory)
      ram inv va acc hel hns hk hp
    refine ⟨(dcTranslateOutcome_bind (canon := fullInventory) hu size run hr hm ht scope).1, ?_⟩
    obtain ⟨ad, v, ok, _⟩ :=
      IsaWitness.ModelIface.Arch.S3DcTranslate.Facts.translateAddress_cache scope size
    simp only [Bind.bind, EStateM.bind, run, ok]
    intro _ _ bad
    cases bad

theorem dcByVaStep {W : Footprint} {x : State} {Iw : State → Prop}
    (ram : DataMemoryBacked x) (weak : ∀ v, ExecInvW W x v → Iw v)
    (trap : Trap024OK W x NonSvcExit)
    (leaf : SysLeaf) (mem : leaf ∈ dcByVaLeaves)
    (el a : BitVec 2) (b : BitVec 3) (c : BitVec 4) (e : BitVec 3) (d : BitVec 4)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    Ps W x Iw NonSvcExit (leaf el a b c e d t) := by
  intro u hu
  refine IsaWitness.ModelIface.Step.Export.S3DcVa.facts.dcByVa_leaves weak ?_
    (fun v target hv route => trap v target 24 hv (.inr rfl) route)
    (cacheTranslate ram Iw NonSvcExit) leaf mem el a b c e d t ht u hu
  intro v va fault before hv shape data regs _ _
  obtain ⟨final, run, result⟩ :=
    read_terminal hv.1.1 data before regs va fault before shape rfl rfl
  exact ⟨final, run, readTerminal_nonSvc result⟩

private theorem instrStep {W : Footprint} {x : State} {Iw : State → Prop}
    (ram : DataMemoryBacked x) (mte : featureAt x.regs .FEAT_MTE2 = false)
    (block : ∀ v, ExecInvW W x v → ZeroBlockWellFormed v.regs)
    (weak : ∀ v, ExecInvW W x v → Iw v) (endEL0 : ∀ v, ExecInvW W x v → NonSvcExit v)
    (trap : Trap024OK W x NonSvcExit)
    (hg : _get_SCR_EL3_Type_GCSEn (x.regs.bank_BitVec_64 .SCR_EL3) = 0#1)
    (a b c d e t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (imp : SysImpOut a c)
    (tz : SysTagZeroOut a b c d e) : Ps W x Iw NonSvcExit (AArch64_SysInstr a b c d e t) := by
  have dc (leaf : SysLeaf) (mem : leaf ∈ dcByVaLeaves) (el : BitVec 2) :=
    dcByVaStep ram weak trap leaf mem el (integer_subrange a 1 0) (integer_subrange b 2 0)
      (integer_subrange c 3 0) (integer_subrange e 2 0) (integer_subrange d 3 0) t ht
  have zero (el : BitVec 2) :=
    zvaStep (Iw := Iw) ram mte block trap el (integer_subrange a 1 0)
      (integer_subrange b 2 0) (integer_subrange c 3 0) (integer_subrange e 2 0)
      (integer_subrange d 3 0) t ht
  exact IsaWitness.ModelIface.Step.Export.S3SysCallsSub.facts.instr_step weak trap endEL0 hg
    a b c d e t ht imp
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    zero
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (not_gva_of_out tz)
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (dc _ (by simp [dcByVaLeaves]))
    (not_gzva_of_out tz)


theorem instr_nonSvc {W : Footprint} {r u : State}
    (gap : GapCtx fullInventory W r) (hi : ExecInvW W r u)
    (a b c d e t : Int) (hq : ErrorCallQ u (.sys (.instr a b c d e t))) :
    RunOK2 (ExecInvW W r) (ExecW r) NonSvcExit ((Call.sys (.instr a b c d e t)).run u) := by
  have hs : SysScope (.instr a b c d e t) := hq.scope
  have scope : SysImpOut a c ∧ SysTagZeroOut a b c d e := hq.1.1.1
  obtain ⟨ram, mte, block⟩ := SysErrorCalls.dcInputs gap
  exact systemStepOK (instrStep ram mte block (fun _ hv => hv.1.1)
    (fun _ hv ne => absurd hv.1.1.1.1.user.el0 ne) trap024_nonSvc
    (SysErrorCalls.gcsDisabled gap) a b c d e t hs.2.1 scope.1 scope.2 u hi)

end IsaWitness.Release.Export.SvcOnly
