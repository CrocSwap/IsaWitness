/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.VectorResult
public import IsaWitness.Std.Arch.VectorLogical.RegisterProgram.Defs
import all IsaWitness.Std.Arch.VectorLogical.RegisterProgram.Defs

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorLogical

-- CORE: register logical arithmetic is polymorphic in the vector width.

theorem dataSize_legal (wide : Bool) : Width (dataSize wide) := by
  cases wide <;> simp [Width, dataSize]

theorem maskValue_reads (op : MaskOp) (invert wide : Bool) (n m : Fin 32) :
    ReadsRegs VectorResult.reads (maskValue op invert wide n m) := by
  intro r r' h
  have hn := agree_Z h n (VectorResult.reads_z n)
  have hm := agree_Z h m (VectorResult.reads_z m)
  simp [maskValue, readV, hn, hm]

theorem maskModel_run (op : MaskOp) (invert wide : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (maskModel op invert wide d n m) maskSites d (maskValue op invert wide n m) := by
  intro s
  have read (i : Fin 32) (u : State) := readV_run i (dataSize wide) (dataSize_legal wide) u
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [maskModel, CheckFPAdvSIMDEnabled64, execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
      bind, EStateM.bind, checked]
  | ok unused u =>
    cases op <;>
      simp only [maskModel, CheckFPAdvSIMDEnabled64,
        execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, bind, EStateM.bind,
        checked, Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        Sail.BitVec.castWidth_eq, MaskOp.model, maskValue, maskSites, BtiStep.bumpsState,
        List.foldl_cons, List.foldl_nil] <;> rfl

theorem bitValue_reads (op : VBitOp) (wide : Bool) (d n m : Fin 32) :
    ReadsRegs VectorResult.reads (bitValue op wide d n m) := by
  intro r r' h
  have hd := agree_Z h d (VectorResult.reads_z d)
  have hn := agree_Z h n (VectorResult.reads_z n)
  have hm := agree_Z h m (VectorResult.reads_z m)
  simp [bitValue, readV, hd, hn, hm]

private theorem sail_mask_identity {n : Nat} (x : BitVec n) :
    (BitVec.zero n ^^^ x) &&& sail_ones n = x := by
  simp only [sail_ones, Sail.BitVec.castWidth_eq, BitVec.zero_eq, BitVec.zero_xor]
  change x &&& ~~~(0#n) = x
  simp only [BitVec.zero_xor, BitVec.not_zero, BitVec.and_allOnes]

theorem drawVBitOp (site : Nat) (s : State) :
    ∃ a, ((do (undefined_VBitOp (← occLabel site) ())) : SailM VBitOp) s =
      .ok a (bumpState site s) := ⟨_, rfl⟩

theorem bitModel_run (op : VBitOp) (wide : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (bitModel op wide d n m) bitSites d (bitValue op wide d n m) := by
  intro s
  have read (i : Fin 32) (u : State) := readV_run i (dataSize wide) (dataSize_legal wide) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [bitModel, CheckFPAdvSIMDEnabled64, execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
      bind, EStateM.bind, checked]
  | ok unused u =>
    cases op <;>
      simp only [bitModel, CheckFPAdvSIMDEnabled64,
        execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, bind, EStateM.bind,
        checked, Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        Sail.BitVec.castWidth_eq, bitValue, bitSites, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
        regs, Ones, Zeros, sail_mask_identity]


end IsaWitness.Std.Forms.VectorLogical
