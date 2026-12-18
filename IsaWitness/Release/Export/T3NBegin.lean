/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.T3NPage
public import IsaWitness.Release.Export.T3NStep
public import IsaWitness.Release.Export.T3NLaunchStart
@[expose] public noncomputable section
set_option autoImplicit false
namespace IsaWitness.Release.Export.T3NLaunch
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.L6Retry
open IsaWitness.Release.Export.SvebM1b IsaWitness.Forms.Impl

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

open IsaWitness.Release IsaWitness.Release.Export.CardProgress
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.S3RebuildMem IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.S3RebuildFromFrame IsaWitness.Release.Export.CodeFetchView
set_option maxRecDepth 20000

theorem quietLaunch : QuietPend (seeReset launch).regs :=
  ⟨by decide +kernel, .inl tge⟩

theorem beginStep (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ c acc f, Start real fullInventory launch c acc 0xd503201f#32 f := by
  have hw : codeWord 0x1f#8 0x20#8 0x03#8 0xd5#8 = 0xd503201f#32 := rfl
  have cl : classifyForm 0xd503201f#32 = some Forms.System.Hint.form := by decide +kernel
  have N : NextWordFacts fullInventory launch 0x1f#8 0x20#8 0x03#8 0xd5#8 :=
    { hcfg := cfg0
      hal := by rw [pc]; decide
      hcode := by rw [pc]; exact code0 ⟨rfl,fun _ => rfl⟩
      hcls := by rw [hw]; exact ⟨_,cl,by decide +kernel⟩
      hldxp := by rw [hw]; decide +kernel
      himp := by rw [hw]; decide +kernel
      hesb := by rw [hw]; decide +kernel
      h357 := by
        rw [hw]
        exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
      hretry := by
        rw [hw]; intro f0 f h0 hab
        rw [cl] at h0; cases h0
        have above : (match classifyFormAbove Forms.System.Hint.form.seeIndex 0xd503201f#32 with
          | some g => (fullInventory g).isSome
          | none => true) = true := by decide +kernel
        rw [hab] at above; exact above }
  have e := seeReset_launch
  refine IsaWitness.Release.Export.S3RebuildStart.start_of_entry (s := launch)
    (by rw [e]; exact chip) (by rw [e]; exact maintained) (by rw [e]; exact entryRun)
    (by rw [e]; exact cfgScope) (by rw [e]; exact emu) (by rw [e]; exact userP)
    (b0 := 0x1f#8) (b1 := 0x20#8) (b2 := 0x03#8) (b3 := 0xd5#8)
    (by rw [e]; exact N) ?_ (fun _ _ h => h)
  have hl : featureAt launch.regs .FEAT_LS64 = false := by decide +kernel
  rw [e,hl]; intro h; cases h

theorem launchSteps (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ u v t, Step real launch u ∧ Step real u v ∧ Step real v t := by
  obtain ⟨_,_,_,B⟩ := beginStep real
  exact three B quietLaunch
end IsaWitness.Release.Export.T3NLaunch
