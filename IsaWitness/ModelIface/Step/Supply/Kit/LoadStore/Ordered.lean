/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open IsaWitness.Std.LdstKit
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Kit.LoadStore.Ordered
noncomputable section
theorem memReady_of_regs_eq {s t : State} (h : t.regs = s.regs) (hm : MemReady s) : MemReady t :=
  ⟨by rw [h]; exact hm.el0, by rw [h]; exact hm.nRW,
   by rw [h]; exact hm.noAArch32Above, by rw [h]; exact hm.aa64el0,
   by rw [h]; exact hm.securityEncoding, by rw [h]; exact hm.implementationParameters⟩

end
end IsaWitness.ModelIface.Step.Supply.Kit.LoadStore.Ordered

namespace IsaWitness.Std.LdstKit
export IsaWitness.ModelIface.Step.Supply.Kit.LoadStore.Ordered (memReady_of_regs_eq)
end IsaWitness.Std.LdstKit
