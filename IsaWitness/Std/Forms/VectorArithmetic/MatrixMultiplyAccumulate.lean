/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.LongReduce
public import IsaWitness.Std.Forms.VectorArithmetic.Parts
public import IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate
set_option autoImplicit false
set_option maxRecDepth 1024

private abbrev CellCarry := Int × BitVec 32
private abbrev MatrixCarry := Int × BitVec 128 × BitVec 32

private def dotStep (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (carry : CellCarry) (k : Nat) : CellCarry :=
  let p := byteProduct unsignedA unsignedB a b row col k
  (p, BitVec.addInt carry.2 p)

private noncomputable def dotBody (op1_unsigned op2_unsigned : Bool)
    (op1 op2 : BitVec 128) (i j k : Int) (carry : CellCarry) : SailM (ForInStep CellCarry) := do
  let (_, sum) := carry
  let out ← do
    let w__1 ← Elem_read op1 (8 * i + k) 8
    let w__2 ← asl_Int w__1 op1_unsigned
    let w__3 ← Elem_read op2 (8 * j + k) 8
    let w__4 ← asl_Int w__3 op2_unsigned
    let prod : Int := w__2 * w__4
    let sum : BitVec 32 := BitVec.addInt sum prod
    pure (prod, sum)
  pure (.yield out)

private theorem dotBody_run (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (rowBound : row < 2) (colBound : col < 2) (k : Nat) (laneBound : k < 8)
    (carry : CellCarry) (s : State) :
    dotBody unsignedA unsignedB a b row col k carry s =
      .ok (.yield (dotStep unsignedA unsignedB a b row col carry k)) s := by
  rcases carry with ⟨prior, sum⟩
  have ra := element_run a (8 * row + k) 8 (by omega) s
  have rb := element_run b (8 * col + k) 8 (by omega) s
  have rowIndex : 8 * (row : Int) + k = ((8 * row + k : Nat) : Int) :=
    Int.ofNat_add_ofNat (8 * row) k
  have colIndex : 8 * (col : Int) + k = ((8 * col + k : Nat) : Int) :=
    Int.ofNat_add_ofNat (8 * col) k
  simp only [dotBody, dotStep, byteProduct, rowIndex, colIndex, bind, EStateM.bind, ra, rb,
    extendedLane_run (by decide : 0 < 8), pure, EStateM.pure]

private noncomputable def dotLoop (unsignedA unsignedB : Bool) (a b : BitVec 128)
    (row col : Int) (initial : CellCarry) : SailM CellCarry :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds 8) initial
    (dotBody unsignedA unsignedB a b row col)) pure

private theorem dotLoop_run (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (rowBound : row < 2) (colBound : col < 2) (initial : CellCarry) (s : State) :
    dotLoop unsignedA unsignedB a b row col initial s =
      .ok ((List.range' 0 8).foldl (dotStep unsignedA unsignedB a b row col) initial) s := by
  simp only [dotLoop, RangeFold.run _ _ _ (dotBody_run unsignedA unsignedB a b row col rowBound colBound),
    EStateM.bind, pure, EStateM.pure]

private theorem fold_dot_snd (unsignedA unsignedB : Bool) (a b : BitVec 128) (row col : Nat)
    (initial : CellCarry) :
    ((List.range' 0 8).foldl (dotStep unsignedA unsignedB a b row col) initial).2 =
      dot unsignedA unsignedB a b row col initial.2 :=
  fold_project (List.range' 0 8) Prod.snd (dotStep unsignedA unsignedB a b row col)
    (fun sum k => BitVec.addInt sum (byteProduct unsignedA unsignedB a b row col k))
    (by intros; rfl) initial

private noncomputable def colBody (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (row col : Int) (carry : MatrixCarry) : SailM (ForInStep MatrixCarry) := do
  let (prod, result, _) := carry
  let out ← do
    let sum ← Elem_read c (2 * row + col) 32
    let (prod, sum) ← dotLoop unsignedA unsignedB a b row col (prod, sum)
    let result ← Elem_set result (2 * row + col) 32 sum
    pure (prod, result, sum)
  pure (.yield out)

private def colStep (unsignedA unsignedB : Bool) (a b c : BitVec 128) (row : Nat)
    (carry : MatrixCarry) (col : Nat) : MatrixCarry :=
  let i := 2 * row + col
  let accumulated := (List.range' 0 8).foldl (dotStep unsignedA unsignedB a b row col)
    (carry.1, element c i 32)
  (accumulated.1, insert carry.2.1 i 32 accumulated.2, accumulated.2)

private theorem colBody_run (unsignedA unsignedB : Bool) (a b c : BitVec 128) (row col : Nat)
    (rowBound : row < 2) (colBound : col < 2) (carry : MatrixCarry) (s : State) :
    colBody unsignedA unsignedB a b c row col carry s =
      .ok (.yield (colStep unsignedA unsignedB a b c row carry col)) s := by
  rcases carry with ⟨prior, seed, sum⟩
  have fits : (2 * row + col + 1) * 32 ≤ 128 := by omega
  have loc : 2 * (row : Int) + col = ((2 * row + col : Nat) : Int) :=
    Int.ofNat_add_ofNat (2 * row) col
  have read := element_run c (2 * row + col) 32 fits s
  have write (word : BitVec 32) := insert_run seed (2 * row + col) 32 word fits s
  simp only [colBody, colStep, loc, bind, EStateM.bind, read,
    dotLoop_run unsignedA unsignedB a b row col rowBound colBound, write, pure, EStateM.pure]

private noncomputable def colLoop (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (row : Int) (initial : MatrixCarry) : SailM MatrixCarry :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds 2) initial
    (colBody unsignedA unsignedB a b c row)) pure

private def rowStep (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (carry : MatrixCarry) (row : Nat) : MatrixCarry :=
  (List.range' 0 2).foldl (colStep unsignedA unsignedB a b c row) carry

private theorem colLoop_run (unsignedA unsignedB : Bool) (a b c : BitVec 128) (row : Nat)
    (rowBound : row < 2) (initial : MatrixCarry) (s : State) :
    colLoop unsignedA unsignedB a b c row initial s =
      .ok (rowStep unsignedA unsignedB a b c initial row) s := by
  simp only [colLoop, rowStep, EStateM.bind,
    RangeFold.run _ _ _ (colBody_run unsignedA unsignedB a b c row · rowBound),
    pure, EStateM.pure]

private noncomputable def rowBody (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (row : Int) (carry : MatrixCarry) : SailM (ForInStep MatrixCarry) := do
  let out ← colLoop unsignedA unsignedB a b c row carry
  pure (.yield out)

private theorem rowBody_run (unsignedA unsignedB : Bool) (a b c : BitVec 128) (row : Nat)
    (rowBound : row < 2) (initial : MatrixCarry) (s : State) :
    rowBody unsignedA unsignedB a b c row initial s =
      .ok (.yield (rowStep unsignedA unsignedB a b c initial row)) s := by
  simp only [rowBody, bind, EStateM.bind, colLoop_run unsignedA unsignedB a b c row rowBound,
    pure, EStateM.pure]

private noncomputable def rowLoop (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (initial : MatrixCarry) : SailM MatrixCarry :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds 2) initial
    (rowBody unsignedA unsignedB a b c)) pure

private theorem colStep_output (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (row col : Nat) (carry : MatrixCarry) :
    (colStep unsignedA unsignedB a b c row carry col).2.1 =
      insert carry.2.1 (2 * row + col) 32
        (dot unsignedA unsignedB a b row col (element c (2 * row + col) 32)) := by
  simp only [colStep, fold_dot_snd]

private theorem fold_matrix (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (initial : MatrixCarry) :
    ((List.range' 0 2).foldl (rowStep unsignedA unsignedB a b c) initial).2.1 =
      result unsignedA unsignedB a b c := by
  have seed :
      (List.range' 0 4).foldl
        (fun out i => insert out i 32 (cell unsignedA unsignedB a b c i)) initial.2.1 =
      result unsignedA unsignedB a b c := by
    simp only [result, insert_aligned _ _ _ (by decide : 0 < 32)]
    exact fold_seed (cell unsignedA unsignedB a b c) (by decide : 0 < 32)
      (by decide : 4 * 32 = 128) initial.2.1 0
  rw [← seed]
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil,
    rowStep, colStep_output]
  rfl

private theorem rowLoop_run (unsignedA unsignedB : Bool) (a b c : BitVec 128)
    (initial : MatrixCarry) (s : State) :
    (do let out ← rowLoop unsignedA unsignedB a b c initial; pure out.2.1 : SailM (BitVec 128)) s =
      .ok (result unsignedA unsignedB a b c) s := by
  simp only [rowLoop, bind, EStateM.bind, RangeFold.run _ _ _ (rowBody_run unsignedA unsignedB a b c),
    pure, EStateM.pure, fold_matrix]

private noncomputable def matPhases (unsignedA unsignedB : Bool) (a b c : BitVec 128) :
    SailM (BitVec 128) := do
  ArmFull.assert ((Sail.BitVec.length b) == 128) "sail-inputs/03-v8_base.sail:13330.20-13330.21"
  let seed ← Sail.BitVec.castWidth <$> undefined_bitvector_at (← occLabel 837) (Sail.BitVec.length b)
  let sum ← undefined_bitvector_at (← occLabel 838) 32
  let prod ← undefined_int_at (← occLabel 839) ()
  let (_, out, _) ← rowLoop unsignedA unsignedB a b c (prod, seed, sum)
  pure (Sail.BitVec.castWidth out)

private theorem mat_eq (unsignedA unsignedB : Bool) (a b c : BitVec 128) :
    MatMulAdd c a b unsignedA unsignedB = matPhases unsignedA unsignedB a b c := by
  unfold MatMulAdd matPhases rowLoop rowBody colLoop colBody dotLoop dotBody RangeFold.bounds
  rfl

private theorem matrix_run (unsignedA unsignedB : Bool) (a b c : BitVec 128) (s : State) :
    MatMulAdd c a b unsignedA unsignedB s =
      .ok (result unsignedA unsignedB a b c) (BtiStep.bumpsState sites s) := by
  rw [mat_eq]
  simp only [matPhases, Sail.BitVec.length, beq_self_eq_true, ArmFull.assert, bind, EStateM.bind,
    Functor.map, EStateM.map, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    Sail.BitVec.castWidth_eq, sites, BtiStep.bumpsState, List.foldl]
  apply rowLoop_run

theorem value_reads (unsignedA unsignedB : Bool) (d m n : Fin 32) :
    ReadsRegs VectorResult.reads (value unsignedA unsignedB d m n) := by
  intro r other agree
  have hd := agree_Z agree d (VectorResult.reads_z d)
  have hm := agree_Z agree m (VectorResult.reads_z m)
  have hn := agree_Z agree n (VectorResult.reads_z n)
  simp [value, readV, hd, hm, hn]

theorem model_run (unsignedA unsignedB : Bool) (d m n : Fin 32) :
    VectorResult.ResultEquation (model unsignedA unsignedB d m n) sites d
      (value unsignedA unsignedB d m n) := by
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [model, execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
      CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok op t =>
    have read (reg : Fin 32) := readV_run reg 128 (dataSize_legal true) t
    simp only [model, execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
      CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, read, matrix_run, value]

end IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate
