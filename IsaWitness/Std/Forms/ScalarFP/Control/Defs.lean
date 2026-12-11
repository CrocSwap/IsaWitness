/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.VectorResult

@[expose] public section

/-! Common scalar FP operand widths, FPCR read, and merging effects. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.ScalarFP

inductive Format where
  | half | single | double

@[reducible] def Format.bits : Format → Nat
  | .half => 16
  | .single => 32
  | .double => 64

def Format.select (ftype : BitVec 2) : Option Format :=
  match ftype.toNat with
  | 0 => some .single
  | 1 => some .double
  | 2 => none
  | _ => some .half

noncomputable def formatModel (ftype : BitVec 2) (body : Format → SailM Unit) : SailM Unit :=
  match Format.select ftype with
  | none => sailThrow (.Error_Undefined ())
  | some .half => FeatureGate.guard .FEAT_FP16 (body .half) (sailThrow (.Error_Undefined ()))
  | some .single => body .single
  | some .double => body .double

def formatProgram (ftype : BitVec 2) (body : Format → Prog) : Prog :=
  match Format.select ftype with
  | none => .raise (fun _ => .Error_Undefined ())
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16)
      (body .half) (.raise (fun _ => .Error_Undefined ()))
  | some .single => body .single
  | some .double => body .double

-- CORE: The frozen model's trap-support constants retain the writable FPCR exception bits.
def fpcrAt (r : Regs) : BitVec 64 := r.FPCR &&& ~~~0xFFFFFFFFF80040F8#64

def mergeIfFull (fpcr : BitVec 64) (full : Bool) (r : Regs) : Bool :=
  featureAt r .FEAT_AFP && full && _get_FPCRType_NEP fpcr == 1#1

def mergePlan (fpcr : BitVec 64) (r : Regs) : Bool × List Nat :=
  if streaming r then
    (mergeIfFull fpcr (fullA64Plan r).1 r, (fullA64Plan r).2)
  else (mergeIfFull fpcr true r, [])

noncomputable def askMerging (fpcr : Regs → BitVec 64) (k : Bool → Prog) : Prog :=
  let select := fun full => testRegs (fun r => mergeIfFull (fpcr r) full r) (k true) (k false)
  testRegs streaming (askFullA64 select) (select true)

end IsaWitness.Std.Forms.ScalarFP
