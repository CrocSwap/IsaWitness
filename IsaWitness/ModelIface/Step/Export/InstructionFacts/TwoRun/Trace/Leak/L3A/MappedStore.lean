/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedStore
set_option autoImplicit false

theorem start_get :
    ∀ (x : Nat),
      Eq.{1} (Std.ExtHashMap.get?.{0, 0} IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start.mem x)
        (IsaWitness.ModelIface.Step.Leak.L3A.Mapped.lookup x) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start_get

theorem start_mem :
    Eq.{1} (IsaWitness.Std.Translate.memOf IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start)
      fun (a : Nat) =>
      Option.getD.{0} (IsaWitness.ModelIface.Step.Leak.L3A.Mapped.lookup a) (0 : BitVec (8 : Nat)) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start_mem

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedStore
