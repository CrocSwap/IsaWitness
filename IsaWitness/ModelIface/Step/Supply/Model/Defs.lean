/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

/-! # `ModelIface.Step.Supply.Model.Defs`:
    Leaf defs for `Step/Supply` (`asimdDescriptorModel`, `fullA64Plan`, `ReadsRegs`, D1136) -/

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.ModelIface.Step.Supply.ModelDefs

noncomputable def asimdDescriptorModel (memop : MemOp) (nontemporal tagchecked : Bool)
    (adjust : AccessDescriptor → AccessDescriptor) : SailM AccessDescriptor := do
  let seed ← (Undef.model .AccessDescriptor).run (← occLabel 769)
  let pstate ← readReg Register.PSTATE
  let current ← readReg Register.PSTATE
  let security ← SecurityStateAtEL current.EL
  let mpam ← GenMPAMcurEL .AccessType_ASIMD
  let streaming ← InStreamingMode ()
  let transactional ← (do
    if (← HaveTME ()) then
      let tstate ← readReg Register.TSTATE
      pure (tstate.depth >b 0)
    else pure false : SailM Bool)
  pure (adjust (accASIMD memop nontemporal tagchecked seed pstate.EL security mpam streaming
      transactional))

def fullA64Plan (r : Regs) : Bool × List Nat :=
  if featureAt r .FEAT_SME_FA64 then
    if hostAt r || fullA64El1 r then
      (!(el2At r && !fullA64El2 r) && !(hasEL3 r && !fullA64El3 r), hostSites r ++ el2Sites r)
    else (false, hostSites r)
  else (false, [])

def ReadsRegs {α : Type} (ls : List Loc) (f : Regs → α) : Prop :=
  ∀ r r', Agree ls r r' → f r = f r'

end IsaWitness.ModelIface.Step.Supply.ModelDefs
