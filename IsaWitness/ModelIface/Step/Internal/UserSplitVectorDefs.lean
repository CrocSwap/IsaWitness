/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore.Defs

@[expose] public noncomputable section
open Sail
open ArmFull
open IsaWitness.Std
open Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.SimdReg
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace IsaWitness.Std.Leak.Split
set_option autoImplicit false

def seed := SimdReg.updateZ 0 1#2048 IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start.regs

def Clears (p : Prog) : Prop :=
  ∀ s : State, s.regs = seed →
    ∃ t, p.run s = .ok () t ∧ t.regs = start.regs ∧ t.mem = s.mem

end IsaWitness.Std.Leak.Split
