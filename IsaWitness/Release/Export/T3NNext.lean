/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.T3NPage
public import IsaWitness.Release.Export.T3NReady
public import IsaWitness.Release.Export.T3NCode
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

theorem next1 {real : Type} [SailReal real] [SailReal.Laws real]
    {s t f : State} {c : Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (h : Carry s t) (B : Start real fullInventory s c acc w f)
    (cy : UserCycle real fullInventory s t) (p : Page t)
    (pc : s.regs._PC = 0xffffe3b2e0c0#64) :
    ∃ c' a f', Start real fullInventory t c' a 0xd280001d#32 f' := by
  have hp : (seeReset t).regs._PC = 0xffffe3b2e0c4#64 := h.pc.trans (congrArg (· + 4#64) pc)
  have hw : codeWord 0x1d#8 0#8 0x80#8 0xd2#8 = 0xd280001d#32 := rfl
  have cl := entryMoves.1.1
  have N : NextWordFacts fullInventory (seeReset t) 0x1d#8 0#8 0x80#8 0xd2#8 :=
    { hcfg := h.scope B cy p (by rw [h.pc,pc]; decide)
        (by rw [h.pc,pc]; exact descEntry.2.1)
      hal := by rw [hp]; decide
      hcode := by rw [hp]; exact code1 p.reset
      hcls := by rw [hw]; exact ⟨_, cl, by decide +kernel⟩
      hldxp := by rw [hw]; decide +kernel
      himp := by rw [hw]; decide +kernel
      hesb := by rw [hw]; decide +kernel
      h357 := by
        rw [hw]
        exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
      hretry := by
        rw [hw]; intro f0 f h0 hab
        rw [cl] at h0; cases h0
        have above : (match classifyFormAbove Forms.MoveWide.Movz.form.seeIndex 0xd280001d#32 with
          | some g => (fullInventory g).isSome
          | none => true) = true := by decide +kernel
        rw [hab] at above; exact above }
  exact rebuild B h.ctrl cy (h.data B cy) N


theorem next2 {real : Type} [SailReal real] [SailReal.Laws real]
    {s t f : State} {c : Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (h : Carry s t) (B : Start real fullInventory s c acc w f)
    (cy : UserCycle real fullInventory s t) (p : Page t)
    (pc : s.regs._PC = 0xffffe3b2e0c4#64) :
    ∃ c' a f', Start real fullInventory t c' a 0xd280001e#32 f' := by
  have hp : (seeReset t).regs._PC = 0xffffe3b2e0c8#64 := h.pc.trans (congrArg (· + 4#64) pc)
  have hw : codeWord 0x1e#8 0#8 0x80#8 0xd2#8 = 0xd280001e#32 := rfl
  have cl := entryMoves.2.1
  have N : NextWordFacts fullInventory (seeReset t) 0x1e#8 0#8 0x80#8 0xd2#8 :=
    { hcfg := h.scope B cy p (by rw [h.pc,pc]; decide)
        (by rw [h.pc,pc]; exact descEntry.2.2)
      hal := by rw [hp]; decide
      hcode := by rw [hp]; exact code2 p.reset
      hcls := by rw [hw]; exact ⟨_, cl, by decide +kernel⟩
      hldxp := by rw [hw]; decide +kernel
      himp := by rw [hw]; decide +kernel
      hesb := by rw [hw]; decide +kernel
      h357 := by
        rw [hw]
        exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
      hretry := by
        rw [hw]; intro f0 f h0 hab
        rw [cl] at h0; cases h0
        have above : (match classifyFormAbove Forms.MoveWide.Movz.form.seeIndex 0xd280001e#32 with
          | some g => (fullInventory g).isSome
          | none => true) = true := by decide +kernel
        rw [hab] at above; exact above }
  exact rebuild B h.ctrl cy (h.data B cy) N

end IsaWitness.Release.Export.T3NLaunch
