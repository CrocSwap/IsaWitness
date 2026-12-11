/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorPermute.Program
public import IsaWitness.Std.Forms.VectorPermute.Execute.Defs
import all IsaWitness.Std.Forms.VectorPermute.Execute.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorPermute

theorem value_reads {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool) (n m : Fin 32) :
    ReadsRegs VectorResult.reads (value mode l high n m) := by
  intro a b h
  have hn := agree_Z h n (VectorResult.reads_z n)
  have hm := agree_Z h m (VectorResult.reads_z m)
  simp [value, readV, hn, hm]

private noncomputable def loop {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool)
    (a b seed : BitVec (dataSize wide)) : SailM (BitVec (dataSize wide)) :=
  match mode with
  | .transpose => transposeLoop l.bits high.toNat l.pairs a b seed
  | .unzip => unzipLoop l.bits high.toNat l.lanes (joined a b) seed
  | .zip => zipLoop l.bits l.pairs (high.toNat * (l.pairs : Int)) a b seed

private theorem loop_run {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool)
    (a b seed : BitVec (dataSize wide)) (s : State) :
    loop mode l high a b seed s = .ok (math mode l high a b) s := by
  cases mode
  · exact transposeLoop_run l high a b seed s
  · exact unzipLoop_run l high a b seed s
  · exact zipLoop_run l high a b seed s

private noncomputable def phases {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool)
    (d n m : Fin 32) : SailM Unit := do
  let width := dataSize wide
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth ) <$> (V_read n.val width))) : SailM (BitVec width))
  let b ← ((do ((Sail.BitVec.castWidth ) <$> (V_read m.val width))) : SailM (BitVec width))
  let seed ← ((do ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel (site mode))
    (Sail.Int.toNatChecked (width : Int))))) : SailM (BitVec width))
  let out ← loop mode l high a b seed
  V_set d.val width (Sail.BitVec.castWidth out)

private theorem phases_eq {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool)
    (d n m : Fin 32) : model mode l high d n m = phases mode l high d n m := by
  cases mode <;> rfl

private theorem phases_run {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (phases mode l high d n m) (sites mode) d (value mode l high n m) := by
  intro s
  have read (i : Fin 32) (u : State) := readV_run i (dataSize wide) (dataSize_legal wide) u
  have draw s' : BtiStep.bumpsState (sites mode) s' = bumpState (site mode) s' := by cases mode <;> rfl
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok unused u =>
    simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, read, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, loop_run, value, draw]

theorem model_run {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model mode l high d n m) (sites mode) d (value mode l high n m) :=
  (phases_eq mode l high d n m).symm ▸ phases_run mode l high d n m

end IsaWitness.Std.Forms.VectorPermute
