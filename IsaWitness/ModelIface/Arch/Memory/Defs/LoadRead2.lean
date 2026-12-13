/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Memory.Defs.StorePair
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.LoadRead2` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.LoadRead2`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false

namespace IsaWitness.Std.Mem.Store

/-- Both virtual translations of an ASIMD 16-byte load, in low-to-high order. -/
def VectorReadPost (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg)
    (aligned : Bool) (value : BitVec 128) (t : State) : Prop :=
  ∃ low high : BitVec 64, ∃ middle : State,
    value = high.append low ∧
    ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low middle ∧
    ReadPost middle (translate c (memOf middle) (accessOf acc aligned) (BitVec.addInt va 8))
      c.ee 8 high t

end IsaWitness.Std.Mem.Store
