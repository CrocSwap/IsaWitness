/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Trap
public import IsaWitness.Cycle.Interface.SveV1.C
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1.Pattern
open IsaWitness.ModelIface.Model Exception
set_option autoImplicit false

def Taken (x z : State) : Prop :=
  z.regs.__BranchTaken = true ∧ z.regs.gpr = x.regs.gpr ∧
  z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = x.regs._PC ∧
  z.regs.PSTATE.N = x.regs.PSTATE.N ∧ z.regs.PSTATE.Z = x.regs.PSTATE.Z ∧
  z.regs.PSTATE.C = x.regs.PSTATE.C ∧ z.regs.PSTATE.V = x.regs.PSTATE.V ∧
  (z.mem ≠ x.mem → ∃ va a, SveAbortTrace va a x.regs z)

def ByteWrite (ld : Bool) (w : BitVec 32) (x z : State) : Prop :=
  if ld then ∃ val, z.regs = SimdReg.updateZ (w.extractLsb' 0 5).toFin val x.regs
  else z.regs = x.regs

def Transfer (ld : Bool) (w : BitVec 32) (x : State)
    (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ z, res = .ok () z ∧ ByteWrite ld w x z) ∨
  (∃ z, res = .error (.User (.Error_ExceptionTaken ())) z ∧ Taken x z)

def ByteExit (ld : Bool) (w : BitVec 32) (x : State)
    (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∀ z, res = .ok () z → ByteWrite ld w x z) ∧
  (∀ z, res = .error (.User (.Error_Undefined ())) z → z.mem = x.mem) ∧
  (∀ z, res = .error (.User (.Error_ExceptionTaken ())) z → Taken x z)

end IsaWitness.Std.SveV1.Pattern
