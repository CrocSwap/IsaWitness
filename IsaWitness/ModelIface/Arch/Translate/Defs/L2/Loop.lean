/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Perms
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.CAS
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.MA
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.OP
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageLoopBodies
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Igp

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.Loop` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.Loop`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Loop.StageLoopBodies

variable {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}


abbrev S1Tup := AccessDescriptor × AddressDescriptor × BitVec 128 × FaultRecord × BitVec 128 ×
    BitVec 128 × Bool ×
  Bool × TTWState

def alignFault (c : Cfg) (acc : AccessDescriptor) (aligned : Bool) (d : BitVec 64) : Bool :=
  !(accessOf acc aligned).fetch && (c.attrs (accessOf acc aligned) d.toNat).device && !(accessOf acc
      aligned).aligned

end IsaWitness.Std.Translate.Proof
