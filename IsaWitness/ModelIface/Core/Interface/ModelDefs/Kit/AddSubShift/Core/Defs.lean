/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.AddSubShift.Core.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Forms.AddSubShift
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.AddSubImm
set_option autoImplicit false
/-- Xn at 64 bits, XZR for 31. -/
@[expose] def rd64 (n : BitVec 5) (r : Regs) : BitVec 64 := if n.toNat = 31 then 0#64 else
    (r.gpr[n.toNat]?).getD 0

@[expose] def writeX64 (d : BitVec 5) (v : BitVec 64) (r : Regs) : Regs :=
  if d.toNat = 31 then r else { r with gpr := r.gpr.setIfInBounds d.toNat v }

structure Fields where
  sf : BitVec 1
  shift : BitVec 2
  Rm : BitVec 5
  imm6 : BitVec 6
  Rn : BitVec 5
  Rd : BitVec 5

/-- The decode's UNDEFINED guards, verbatim. -/
@[expose] def bad (x : Fields) : Bool :=
  (x.shift == 0b11#2) || ((x.sf == 0#1) && (BitVec.setWidth 1 (BitVec.join1 [BitVec.access x.imm6
      5]) == 1#1))

@[expose] def readsList : List Loc := (List.finRange 31).map Loc.gpr ++ BtiStep.btiReads

end IsaWitness.Std.Forms.AddSubShift
