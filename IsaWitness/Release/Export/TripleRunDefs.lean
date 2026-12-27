/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TripleBodyDefs
public import IsaWitness.Release.Export.TripleLanesDefs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Std.Translate
namespace IsaWitness.Release.Export.Memory.Triple
set_option autoImplicit false

structure Image (s : State) (c : Cfg) : Prop where
  base : (projRegs s).gpr 1 = 0xff0#64
  data : Layout s
  fetch : ∃ pa, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,none)
  bt : featureAt s.regs .FEAT_BTI = true
  clear : s.regs.PSTATE.BTYPE = 0#2
  simd : Enabled s.regs

end IsaWitness.Release.Export.Memory.Triple
