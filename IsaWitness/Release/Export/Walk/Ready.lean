/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.QuietPollDefs
public import IsaWitness.ModelIface.Core.Export.RationalReal
public import IsaWitness.Release.Export.FetchBackedDefs
public import IsaWitness.Release.Export.S3RebuildDefs

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Arch.Export.QuietPoll
set_option autoImplicit false

/-- Common cycle-start conditions. Incoming BTYPE belongs to each site's
BTI check, since an indirect branch can leave it nonzero. -/
structure Ready (s : State) (pc : BitVec 64) (w : BitVec 32) : Prop where
  atPC : s.regs._PC = pc
  el : s.regs.PSTATE.EL = 0#2
  quiet : QuietPend s.regs
  next : Register.BTypeNext.get (seeReset s).regs = 0#2
  aligned : pc.toNat % 4 = 0
  code : ∃ b0 b1 b2 b3, codeWord b0 b1 b2 b3 = w ∧ CodeAtPC (seeReset s) pc b0 b1 b2 b3
  backed : ∀ i < 4, FetchBacked (seeReset s) (pc + BitVec.ofNat 64 i)
  start : ∃ c acc f, IsaWitness.Release.Export.S3Rebuild.Start Rat fullInventory s c acc w f

end IsaWitness.Release.Export.Walk
