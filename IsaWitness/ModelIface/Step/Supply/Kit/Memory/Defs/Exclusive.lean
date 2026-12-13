/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace IsaWitness.Std.LdstKit
noncomputable section
def exclLoadSingleProg (acqrel : Bool) (dsz regsize : Nat) (Rn Rt : BitVec 5) : Prog :=
  .bump 4435 <| .bump 4436 <|
  accExLDSTProg .MemOp_LOAD acqrel (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.setExclusive addr (dbytes dsz))) fun _ =>
  .call (fun _ => .mem (.read addr (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
      (speExtendedTail (exclArBit acqrel) 1#1 0#1 true)

/-! ## Single-register Exclusive Stores (`STXR*`, `STLXR*`) -/

end
end IsaWitness.Std.LdstKit
