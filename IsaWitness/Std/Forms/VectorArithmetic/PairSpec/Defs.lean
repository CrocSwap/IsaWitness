/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorPermute.Layout

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorArithmetic.PairSpec

@[expose] def layout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  Layout.fromEncoding size wide

@[expose] def wideningLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  if size == 3#2 then none else layout wide size

@[expose] def reduceLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  if !wide && size == 2#2 then none else wideningLayout wide size


@[expose] noncomputable def body {q : Bool} (selected : Option (Layout q))
    (execute : Layout q → SailM Unit) : SailM Unit :=
  match selected with
  | none => sailThrow (.Error_Undefined ())
  | some l => execute l

/-- Assemble the guarded vector result from the decoded legal shape. -/
@[expose] def exec {F : Type} {wide : F → Bool} (selected : (x : F) → Option (Layout (wide x)))
    (dst : F → Fin 32) (width : (x : F) → Layout (wide x) → Nat)
    (sites : (x : F) → Layout (wide x) → List Nat)
    (value : (x : F) → (l : Layout (wide x)) → Regs → BitVec (width x l))
    (reads : ∀ x l, ReadsRegs VectorResult.reads (value x l)) : BtiStep.ExecSpec F where
  prog x :=
    match selected x with
    | none => .raise (fun _ => .Error_Undefined ())
    | some l => VectorResult.prog (sites x l) (dst x) (value x l)
  reads := VectorResult.reads
  bti_reads l hl := by simp [VectorResult.reads, hl]
  prog_reads x := by
    cases h : selected x with
    | none => exact .raise (fun _ _ _ => rfl)
    | some l =>
      change Prog.Reads VectorResult.reads (VectorResult.prog (sites x l) (dst x) (value x l))
      unfold VectorResult.prog
      apply checkAdvSimd_reads (by intro loc hl; simp [VectorResult.reads, hl])
      apply BtiStep.bumps_reads
      apply SimdReg.writeV_reads
      · intro loc hl
        simp [VectorResult.reads, hl]
      · intro loc hl
        simp [VectorResult.reads, hl]
      · intro loc hl
        simp [VectorResult.reads, hl]
      · exact VectorResult.reads_z (dst x)
      · exact reads x l

end IsaWitness.Std.Forms.VectorArithmetic.PairSpec
