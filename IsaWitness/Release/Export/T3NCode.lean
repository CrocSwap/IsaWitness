/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.T3NPage
public import IsaWitness.Release.Export.T3NLaunchStart
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.T3NLaunch
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.L6Retry
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
open IsaWitness.Release.Export.CodeFetchView

private theorem atByte {s : State} (p : Page s) (i : Nat) (hi : i < 0x100) :
    el0ReadByte? s (BitVec.ofNat 64 (0xffffe3b2e000 + i)) = some (pageByte i) ∧
    (el0FetchPA? s (BitVec.ofNat 64 (0xffffe3b2e000 + i))).isSome := by
  have hm : memOf s = memOf launch := by unfold memOf; rw [p.same]
  rw [p.guard]
  simpa only [el0FetchPA?, p.cfg, hm] using readByte i hi

theorem code0 {s : State} (p : Page s) :
    CodeAtPC s 0xffffe3b2e0c0#64 0x1f#8 0x20#8 0x03#8 0xd5#8 := by
  have b0 := atByte p 0xc0 (by decide)
  have b1 := atByte p 0xc1 (by decide)
  have b2 := atByte p 0xc2 (by decide)
  have b3 := atByte p 0xc3 (by decide)
  exact ⟨b0.1, b1.1, b2.1, b3.1, b0.2, b1.2, b2.2, b3.2⟩

theorem code1 {s : State} (p : Page s) : CodeAtPC s 0xffffe3b2e0c4#64 0x1d#8 0#8 0x80#8 0xd2#8 := by
  have b0 := atByte p 0xc4 (by decide)
  have b1 := atByte p 0xc5 (by decide)
  have b2 := atByte p 0xc6 (by decide)
  have b3 := atByte p 0xc7 (by decide)
  exact ⟨b0.1, b1.1, b2.1, b3.1, b0.2, b1.2, b2.2, b3.2⟩

theorem code2 {s : State} (p : Page s) : CodeAtPC s 0xffffe3b2e0c8#64 0x1e#8 0#8 0x80#8 0xd2#8 := by
  have b0 := atByte p 0xc8 (by decide)
  have b1 := atByte p 0xc9 (by decide)
  have b2 := atByte p 0xca (by decide)
  have b3 := atByte p 0xcb (by decide)
  exact ⟨b0.1, b1.1, b2.1, b3.1, b0.2, b1.2, b2.2, b3.2⟩

end IsaWitness.Release.Export.T3NLaunch
