/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.T3NPage
public import IsaWitness.Release.Export.T3NNext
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
open IsaWitness.Release.Export.SvebAbiView

structure Point (s : State) : Prop where
  page : Page s
  fp : s.regs.gpr[29] = 0#64
  bt : s.regs.PSTATE.BTYPE = 0#2
  bn : Register.BTypeNext.get s.regs = 0#2
  quiet : QuietPend (seeReset s).regs

structure Step (real : Type) [SailReal real] (s t : State) : Prop where
  run : UserCycle real fullInventory s t
  carry : Carry s t
  post : Point t
  pre : Point s
  desc : descOk s.regs._PC = true
  start : ∃ c acc f w, Start real fullInventory s c acc w f ∧ Initial w ∧ NoUpdate (seeReset s) c acc

theorem Step.guards {real : Type} [SailReal real] {s t : State} (h : Step real s t) :
    t.regs.PSTATE.EL = 0#2 ∧ (abiView t).gpr 29 = 0#64 ∧ (abiView t).mem 0 = none ∧
      (abiView t).mem 8 = none :=
  ⟨h.run.2.2.2, h.post.fp, (h.post.page.guard _).trans read0_launch,
    (h.post.page.guard _).trans read8_launch⟩

theorem takeStep {real : Type} [SailReal real] [SailReal.Laws real]
    {s f : State} {c : Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (B : Start real fullInventory s c acc w f) (p : Point s) (i : Initial w)
    {a : Nat} (m : mapped s.regs._PC a = true) (d : descOk s.regs._PC = true)
    (word : fetchWord? (seeReset s) s.regs._PC = some w) (al : s.regs._PC.toNat % 4 = 0) :
    ∃ t, Step real s t := by
  have nu := p.page.noUpdate B m
  obtain ⟨t,cy⟩ := advance B p.quiet word al (i.arm B.H p.bt)
  have h := i.carry B p.bt nu cy
  exact ⟨t, cy, h, ⟨p.page.after h, h.fp p.fp, h.btype.trans p.bn, next_btypeNext cy,
    h.quiet cy p.quiet⟩, p, d, c, acc, f, w, B, i, nu⟩

/-- Three genuine EL0 instructions starting at the signer's launch address. -/
theorem three {real : Type} [SailReal real] [SailReal.Laws real]
    {f : State} {c : Cfg} {acc : AccessDescriptor}
    (B : Start real fullInventory launch c acc 0xd503201f#32 f)
    (q : QuietPend (seeReset launch).regs) :
    ∃ u v t, Step real launch u ∧ Step real u v ∧ Step real v t := by
  have p : Point launch := ⟨⟨rfl, fun _ => rfl⟩, x29_launch, by decide +kernel, by decide +kernel, q⟩
  have pc : launch.regs._PC = 0xffffe3b2e0c0#64 := pc_launch
  obtain ⟨u,h⟩ := takeStep B p .nop (a := 0x200c0)
    (by rw [pc]; exact checkEntry.1) (by rw [pc]; exact descEntry.1)
    (by rw [pc]; exact fetchWord_of_code (code0 p.page.reset)) (by rw [pc]; decide)
  obtain ⟨_,_,_,B1⟩ := next1 h.carry B h.run h.post.page pc
  have pu : u.regs._PC = 0xffffe3b2e0c4#64 := h.carry.pc.trans (congrArg (· + 4#64) pc)
  obtain ⟨v,j⟩ := takeStep B1 h.post .fp (a := 0x200c4)
    (by rw [pu]; exact checkEntry.2.1) (by rw [pu]; exact descEntry.2.1)
    (by rw [pu]; exact fetchWord_of_code (code1 h.post.page.reset)) (by rw [pu]; decide)
  obtain ⟨_,_,_,B2⟩ := next2 j.carry B1 j.run j.post.page pu
  have pv : v.regs._PC = 0xffffe3b2e0c8#64 := j.carry.pc.trans (congrArg (· + 4#64) pu)
  obtain ⟨t,k⟩ := takeStep B2 j.post .lr (a := 0x200c8)
    (by rw [pv]; exact checkEntry.2.2) (by rw [pv]; exact descEntry.2.2)
    (by rw [pv]; exact fetchWord_of_code (code2 j.post.page.reset)) (by rw [pv]; decide)
  exact ⟨u,v,t,h,j,k⟩
end IsaWitness.Release.Export.T3NLaunch
