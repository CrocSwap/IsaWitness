/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Crypto.PmullResult

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Crypto.Pmull

def half (r : Regs) (reg : Fin 32) (high : Bool) : BitVec 64 :=
  if high then Sail.BitVec.extractLsb (readV reg 128 r) 127 64 else readV reg 64 r

theorem half_run (reg : Fin 32) (high : Bool) (s : State) :
    Vpart_read reg.val high.toNat 64 s = .ok (half s.regs reg high) s := by
  have hreg : (reg.val : Int) ≤ 31 := by omega
  have h0 : 0 ≤ (reg.val : Int) := by omega
  cases high <;>
    simp [Vpart_read, half, Bool.toNat, bind, EStateM.bind, pure, EStateM.pure,
      ArmFull.assert, PreSail.assert, Functor.map, EStateM.map, hreg, h0,
      readV_run reg 64 (by simp [Width]), readV_run reg 128 (by simp [Width]), Sail.BitVec.castWidth_eq, Sail.Int.toNatChecked, Int.toNatChecked]

def value (w : ElementWidth) (high : Bool) (n m : Fin 32) (r : Regs) : BitVec 128 :=
  math w (half r n high) (half r m high)

theorem value_reads (w : ElementWidth) (high : Bool) (n m : Fin 32) :
    ReadsRegs VectorResult.reads (value w high n m) := by
  intro r r' h
  have hn := agree_Z h n (VectorResult.reads_z n)
  have hm := agree_Z h m (VectorResult.reads_z m)
  cases high <;> simp [value, half, readV, hn, hm]

def sites : List Nat := [4675, 4676, 4677]

noncomputable def model (w : ElementWidth) (high : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly d.val 64 w.lanes w.bits m.val n.val high.toNat

private noncomputable def modelPhases (w : ElementWidth) (high : Bool) (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth <$> Vpart_read n.val high.toNat 64
  let b ← Sail.BitVec.castWidth <$> Vpart_read m.val high.toNat 64
  let seed ← ((do (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← occLabel 4675) 128))) : SailM (BitVec 128))
  let x ← ((do (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← occLabel 4676)
    (Sail.Int.toNatChecked (w.bits : Int))))) : SailM (BitVec w.bits))
  let y ← ((do (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← occLabel 4677)
    (Sail.Int.toNatChecked (w.bits : Int))))) : SailM (BitVec w.bits))
  let out ← modelLoop w.bits w.lanes a b x y seed
  V_set d.val (Sail.Int.toNatChecked (2 * (64 : Int))) (Sail.BitVec.castWidth out.2.2)

private theorem phases_eq (w : ElementWidth) (high : Bool) (d n m : Fin 32) :
    model w high d n m = modelPhases w high d n m := rfl

private theorem store_width (d : Fin 32) (x : BitVec 128) (s : State) :
    V_set d.val (Sail.Int.toNatChecked (2 * (64 : Int))) (Sail.BitVec.castWidth x) s =
      V_set d.val 128 x s := rfl

private theorem phases_run (w : ElementWidth) (high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (modelPhases w high d n m) sites d (value w high n m) := by
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp only [modelPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok unused u =>
    simp only [modelPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, half_run,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, modelLoop_run,
      loop_value, math_from, sites, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, value, store_width]

theorem model_run (w : ElementWidth) (high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model w high d n m) sites d (value w high n m) :=
  (phases_eq w high d n m).symm ▸ phases_run w high d n m

end IsaWitness.Std.Forms.Crypto.Pmull
