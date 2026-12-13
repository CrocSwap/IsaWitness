/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.Igp` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.Igp`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option Elab.async false

namespace IsaWitness.Std.Translate.IgpCongr

end IsaWitness.Std.Translate.IgpCongr

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.IgpCongr



end IsaWitness.Std.Translate.Proof
