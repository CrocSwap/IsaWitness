/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureEffects.Defs

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.LoadStore.SIMDStructureAccess.Defs` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open IsaWitness.Std.SimdAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
def structureBaseProg (sites : List Nat) (load : Bool) (rn : BitVec 5) (tag : Bool)
    (k : AccessDescriptor → BitVec 64 → Prog) : Prog :=
  checkAdvSimd <| BtiStep.bumps sites <|
    accASIMDProg (structureOp load) false tag (fun acc => baseProg rn (k acc))
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def writeBaseProg (rn : BitVec 5) (address : BitVec 64) : Prog :=
  if rn.toNat = 31 then setSP address .done else setX rn address .done
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def postProg (rn rm : BitVec 5) (base stride : BitVec 64) : Prog :=
  if rm.toNat = 31 then writeBaseProg rn (base + stride)
  else .peek (rd64 rm) fun offset => writeBaseProg rn (base + offset)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def structureExitProg (rn : BitVec 5) (writeback : Option (BitVec 5)) (base stride : BitVec 64) :
    Prog :=
  match writeback with
  | none => speSIMDFPTail
  | some rm => speSIMDFPTail.thenProg (postProg rn rm base stride)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def structureWrites (load post : Bool) : List Loc :=
  pairWrites (if post then .postIndexed else .offset) load
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
abbrev StructureEffectsAt (load post : Bool) (p : Prog) : Prop :=
  ProgramEffects (structureWrites load post) (structureCalls load) (structureChoices load) p
end IsaWitness.Std.LdstKit
