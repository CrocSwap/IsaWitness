/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.MoveWide.Core.Defs
import all IsaWitness.Std.Forms.MoveWide.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.MoveWide

theorem write_frames (op : MoveWideOp) (x : Fields) : (footprint x).Frames (writeResult op x) := by
  intro r
  unfold footprint writeResult writeX64 Footprint.restore
  by_cases h : x.Rd.toNat < 31
  · have hne : x.Rd.toNat ≠ 31 := by omega
    simp [h, hne, Loc.copy, set_back]
  · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
    simp [he, Loc.copy]

def execProg (op : MoveWideOp) (x : Fields) : Prog :=
  if bad x then .raise (fun _ => .Error_Undefined ())
  else .bump 4658 <|
    .setRegs (fun _ => writeResult op x) (footprint x) (fun _ => write_frames op x) .done

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

-- CORE: the executed MOVE-wide replaces one 16-bit field and follows the architectural zero-register rule.
theorem exec64 (op : MoveWideOp) (x : Fields) (s : State) :
    execute_aarch64_instrs_integer_ins_ext_insert_movewide x.Rd.toNat 64 x.imm op (position x.hw) s =
      .ok () (let bumped := bumpState 4658 s
              { bumped with regs := writeX64 x.Rd (moveResult op x.hw x.imm (rd64 x.Rd s.regs)) s.regs }) := by
  have hpos : ((position x.hw : Nat) : Int) + 15 < 64 := by
    rcases bit2_cases x.hw with h | h | h | h <;> simp only [h] <;> decide
  have hcheck : ((↑(position x.hw) + 15 : Int) <b (↑(64 : Nat) : Int)) = true := decide_eq_true hpos
  have hnonneg : (0 : Int) ≤ ↑(position x.hw) + 15 := by omega
  have htoNat : (↑(position x.hw) + 15 : Int).toNat = position x.hw + 15 := by omega
  delta execute_aarch64_instrs_integer_ins_ext_insert_movewide
  cases op <;> by_cases hd : x.Rd.toNat = 31 <;>
    simp (config := {decide := true}) only [bind, EStateM.bind, Functor.map, EStateM.map,
      PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, castSame, ArmFull.assert, PreSail.assert, hcheck, hnonneg, htoNat, hd, Int.natCast_nonneg, Int.toNat_natCast,
      Sail.Int.toNatChecked, Int.toNatChecked, hpos, decide_true, ↓reduceIte, ↓reduceDIte,
      x_read64_total_spec _ _ x.Rd.isLt, x_write64_total_spec _ _ _ x.Rd.isLt,
      moveResult, writeX64, rd64, bumpState, Zeros] <;> rfl

theorem exec32 (op : MoveWideOp) (x : Fields) (s : State) (hhw : x.hw.getLsbD 1 = false) :
    execute_aarch64_instrs_integer_ins_ext_insert_movewide x.Rd.toNat 32 x.imm op (position x.hw) s =
      .ok () (let bumped := bumpState 4658 s
              { bumped with regs := writeX64 x.Rd (Sail.BitVec.zeroExtend (moveResult op x.hw x.imm (rd32 x.Rd s.regs)) 64) s.regs }) := by
  have hpos : ((position x.hw : Nat) : Int) + 15 < 32 := by
    rcases bit2_cases x.hw with h | h | h | h <;>
      simp (config := {decide := true}) [h, position] at hhw ⊢
  have hcheck : ((↑(position x.hw) + 15 : Int) <b (↑(32 : Nat) : Int)) = true := decide_eq_true hpos
  have hnonneg : (0 : Int) ≤ ↑(position x.hw) + 15 := by omega
  have htoNat : (↑(position x.hw) + 15 : Int).toNat = position x.hw + 15 := by omega
  delta execute_aarch64_instrs_integer_ins_ext_insert_movewide
  cases op <;> by_cases hd : x.Rd.toNat = 31 <;>
    simp (config := {decide := true}) only [bind, EStateM.bind, Functor.map, EStateM.map,
      PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, castSame, ArmFull.assert, PreSail.assert, hcheck, hnonneg, htoNat, hd, Int.natCast_nonneg, Int.toNat_natCast,
      Sail.Int.toNatChecked, Int.toNatChecked, hpos, decide_true, ↓reduceIte, ↓reduceDIte,
      x_read32_total_spec _ _ x.Rd.isLt, x_write32_total_spec _ _ _ x.Rd.isLt,
      moveResult, writeX64, rd32, bumpState, Zeros] <;> rfl

def execSpec (op : MoveWideOp) : BtiStep.ExecSpec Fields :=
    { prog := execProg op, reads := readsList,
      prog_reads := by
        intro x
        unfold execProg
        split
        · exact .raise (fun _ _ _ => rfl)
        · refine .bump <| .setRegs (fun _ _ r r' _ h => ?_) .done
          have hr : result op x r = result op x r' := by
            simp only [result, rd64_agree _ h, rd32_agree _ h]
          intro l hl
          unfold footprint at hl
          split at hl
          · rename_i hrange
            have hne : x.Rd.toNat ≠ 31 := by omega
            simp only [List.mem_singleton] at hl
            subst l
            simp [writeResult, writeX64, hne, hr, Loc.copy, set_after, Vector.getElem_setIfInBounds]
          · simp at hl,
      bti_reads := readsList_bti }

theorem exec_eq (op : MoveWideOp) : BtiStep.ExecEq (execBody op) (execSpec op) := by
  intro x s _
  change execBody op x s = (execProg op x).run s
  cases hb : bad x
  · rcases IsaWitness.Std.Forms.AddSubImm.bit1_cases x.sf with hs | hs
    · have hw : x.hw.getLsbD 1 = false := by simpa [bad, hs] using hb
      simp only [execBody, execProg, result, writeResult, hb, hs, show (0#1 : BitVec 1) ≠ 1#1 by decide,
        Bool.false_eq_true, ↓reduceIte, Prog.run_bump, Prog.run_setRegs, Prog.run_done, exec32 _ _ _ hw]
      rfl
    · simp only [execBody, execProg, result, writeResult, hb, hs, Bool.false_eq_true, ↓reduceIte,
        Prog.run_bump, Prog.run_setRegs, Prog.run_done, exec64]
      rfl
  · simp only [execBody, execProg, hb, ↓reduceIte, Prog.run_raise]; rfl

end IsaWitness.Std.Forms.MoveWide
