/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.AddSubShift.Core.Defs
public import IsaWitness.Std.Kit.AddSubShift.Core.Lemmas
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
public import IsaWitness.Std.Forms.AddSubImm.Core

public section

/-!
# ADD, ADDS, SUB, SUBS (shifted register): the family core

`execute_..._add_sub_shiftedreg d datasize m n setflags amount shift_type sub_op`, proved once for every `S`, `op`:
* `execS64`, `execS32`: the execute (XZR/WZR reads and the discarded XZR write as `if`s, no case split);
* the program: UNDEFINED (a `raise`) for `shift = 11` and for 32 bits with `imm6<5> = 1`, exactly the decode's own
  guards, otherwise the execute's draws and one register update;
* its read footprint (`execSpec`), for `Kit/BtiStep`.
The decode has no draw (`ks = []`).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs IsaWitness.Std.Forms.AddSubImm
set_option autoImplicit false
namespace IsaWitness.Std.Forms.AddSubShift

theorem shiftReg64 (m : BitVec 5) (st : ShiftType) (amt : Nat) (s : State) (h : st ≠ .ShiftType_ROR) :
    ShiftReg (m.toNat : Int) st ((amt : Nat) : Int) 64 s = .ok (shiftV st (rd64 m s.regs) amt) s := by
  unfold ShiftReg
  simp only [bind, EStateM.bind, Functor.map, EStateM.map, x_read64_total_spec _ _ m.isLt]
  cases st <;> first | exact absurd rfl h | rfl

theorem execS64 (Rd Rn Rm : BitVec 5) (amt : Nat) (st : ShiftType) (S op : Bool) (s : State)
    (h : st ≠ .ShiftType_ROR) :
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd.toNat 64 Rm.toNat Rn.toNat S amt st op s =
      .ok () (let s3 := bump3s s
              let rr := AddWithCarry (rd64 Rn s.regs) (opnd2 op (shiftV st (rd64 Rm s.regs) amt)) (cin op)
              { s3 with regs := writeX64 Rd rr.1 (if S then setNZCV rr.2 s3.regs else s3.regs) }) := by
  delta execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
  simp (config := {decide := true}) only [bind, EStateM.bind, Functor.map, EStateM.map, PreSail.occLabel, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure,
    get, getThe, MonadStateOf.get, EStateM.get, Sail.Int.toNatChecked, Int.toNatChecked]
  have cw : ∀ {n : Nat} (v : BitVec n), (BitVec.castWidth v : BitVec n) = v := by
    intro n v; simp only [BitVec.castWidth, ↓reduceDIte, dite_true]
  simp only [x_read64_total_spec _ _ Rn.isLt, shiftReg64 _ _ _ _ h, cw]
  cases S <;> cases op
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply,
      x_write64_total_spec _ _ _ Rd.isLt, Register.PSTATE_get, Register.PSTATE_set]
    simp only [writeX64, rd64, opnd2, cin, setNZCV, bump3s, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

theorem shiftReg32 (m : BitVec 5) (st : ShiftType) (amt : Nat) (s : State) (h : st ≠ .ShiftType_ROR) :
    ShiftReg (m.toNat : Int) st ((amt : Nat) : Int) 32 s = .ok (shiftV st (rd32 m s.regs) amt) s := by
  unfold ShiftReg
  simp only [bind, EStateM.bind, Functor.map, EStateM.map, x_read32_total_spec _ _ m.isLt]
  cases st <;> first | exact absurd rfl h | rfl

theorem execS32 (Rd Rn Rm : BitVec 5) (amt : Nat) (st : ShiftType) (S op : Bool) (s : State)
    (h : st ≠ .ShiftType_ROR) :
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd.toNat 32 Rm.toNat Rn.toNat S amt st op s =
      .ok () (let s3 := bump3s s
              let rr := AddWithCarry (rd32 Rn s.regs) (opnd2 op (shiftV st (rd32 Rm s.regs) amt)) (cin op)
              let r1 := if S then setNZCV rr.2 s3.regs else s3.regs
              { s3 with regs := writeX64 Rd (Sail.BitVec.zeroExtend rr.1 64) r1 }) := by
  delta execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
  simp (config := {decide := true}) only [bind, EStateM.bind, Functor.map, EStateM.map, PreSail.occLabel, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure,
    get, getThe, MonadStateOf.get, EStateM.get, Sail.Int.toNatChecked, Int.toNatChecked]
  have cw : ∀ {n : Nat} (v : BitVec n), (BitVec.castWidth v : BitVec n) = v := by
    intro n v; simp only [BitVec.castWidth, ↓reduceDIte, dite_true]
  simp only [x_read32_total_spec _ _ Rn.isLt, shiftReg32 _ _ _ _ h, cw]
  cases S <;> cases op
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply,
      x_write32_total_spec _ _ _ Rd.isLt, Register.PSTATE_get, Register.PSTATE_set]
    simp only [writeX64, rd32, opnd2, cin, setNZCV, bump3s, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

theorem bit2_cases (b : BitVec 2) : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
  rcases b with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [BitVec.ofNat]

theorem decShift_ne (sh : BitVec 2) (h : sh ≠ 3#2) : decShift sh ≠ .ShiftType_ROR := by
  rcases bit2_cases sh with rfl | rfl | rfl | rfl <;> simp_all [decShift]

theorem decodeShift_run (sh : BitVec 2) (s : State) : DecodeShift sh s = .ok (decShift sh) s := by
  rcases bit2_cases sh with rfl | rfl | rfl | rfl <;> rfl

theorem word_split (w : BitVec 32) (h21 : w.extractLsb' 21 1 = 0#1) :
    w = (((((((w.extractLsb' 31 1 +++ w.extractLsb' 24 7) +++ w.extractLsb' 22 2) +++ (0#1 : BitVec 1)) +++
      w.extractLsb' 16 5) +++ w.extractLsb' 10 6) +++ w.extractLsb' 5 5) +++ w.extractLsb' 0 5) := by
  have h21' : w.getLsbD 21 = false := by
    have := congrArg (fun v : BitVec 1 => v.getLsbD 0) h21
    simpa [BitVec.getLsbD_extractLsb'] using this
  have h21e : w[21] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact h21'
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}) [h21', h21e])
  omega

theorem field_Rd (mid : BitVec 7) (x : Fields) : (encodeG mid x).extractLsb' 0 5 = x.Rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega
theorem field_Rn (mid : BitVec 7) (x : Fields) : (encodeG mid x).extractLsb' 5 5 = x.Rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega
theorem field_imm6 (mid : BitVec 7) (x : Fields) : (encodeG mid x).extractLsb' 10 6 = x.imm6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 6 (rcases i with _ | i; · simp (config := {decide := true}))
  omega
theorem field_Rm (mid : BitVec 7) (x : Fields) : (encodeG mid x).extractLsb' 16 5 = x.Rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega
theorem field_shift (mid : BitVec 7) (x : Fields) : (encodeG mid x).extractLsb' 22 2 = x.shift := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega
theorem field_sf (mid : BitVec 7) (x : Fields) : (encodeG mid x).extractLsb' 31 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeG, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encodeG_inj (mid : BitVec 7) : Function.Injective (encodeG mid) := by
  intro x y h
  have h0 := field_Rd mid x; have h1 := field_Rn mid x; have h2 := field_imm6 mid x; have h3 := field_Rm mid x
  have h4 := field_shift mid x; have h5 := field_sf mid x
  rw [h] at h0 h1 h2 h3 h4 h5
  rw [field_Rd] at h0; rw [field_Rn] at h1; rw [field_imm6] at h2; rw [field_Rm] at h3; rw [field_shift] at h4
  rw [field_sf] at h5
  cases x; cases y; simp_all

theorem encodeG_onto (mid : BitVec 7) (w : BitVec 32) (h : w.extractLsb' 24 7 = mid)
    (h21 : w.extractLsb' 21 1 = 0#1) : ∃ x, encodeG mid x = w :=
  ⟨⟨w.extractLsb' 31 1, w.extractLsb' 22 2, w.extractLsb' 16 5, w.extractLsb' 10 6, w.extractLsb' 5 5,
    w.extractLsb' 0 5⟩, by
    simp only [encodeG]
    conv => rhs; rw [word_split w h21]
    rw [h]⟩

theorem result_frames (S op : Bool) (x : Fields) : (resultFootprint S x).Frames (writeResult S op x) := by
  intro r
  unfold resultFootprint writeResult writeX64 Footprint.restore
  by_cases h : x.Rd.toNat < 31
  · have hne : x.Rd.toNat ≠ 31 := by omega
    cases S <;> simp [h, hne, Loc.copy, setNZCV, set_back]
  · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
    cases S <;> simp [he, Loc.copy, setNZCV]

@[expose] def execProg (S op : Bool) (x : Fields) : Prog :=
  if bad x then .raise (fun _ => .Error_Undefined ())
  else .bump 3918 <| .bump 3919 <| .bump 3920 <|
    .setRegs (fun _ => writeResult S op x) (resultFootprint S x) (fun _ => result_frames S op x) .done

theorem shift_ne_of_bad (x : Fields) (h : bad x = false) : x.shift ≠ 3#2 := by
  intro e; simp [bad, e] at h

theorem exec_eq (S op : Bool) (x : Fields) (s : State) (_ : s.regs.PSTATE.EL = 0#2) :
    execBody S op x s = (execProg S op x).run s := by
  cases hb : bad x
  · have hne := decShift_ne _ (shift_ne_of_bad x hb)
    simp only [execBody, execProg, hb, Bool.false_eq_true, ↓reduceIte, Prog.run_bump, Prog.run_setRegs,
      Prog.run_done]
    rcases bit1_cases x.sf with hs | hs
    · simp only [hs, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, execS32 _ _ _ _ _ _ _ _ hne]
      simp only [writeResult, result, hs, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
      rfl
    · simp only [hs, ↓reduceIte, execS64 _ _ _ _ _ _ _ _ hne]
      simp only [writeResult, result, hs, ↓reduceIte]
      rfl
  · simp only [execBody, execProg, hb, ↓reduceIte, Prog.run_raise]
    rfl

theorem result_agree (S op : Bool) (x : Fields) {r r' : Regs} (h : Agree readsList r r') :
    result S op x r = result S op x r' := by
  simp only [result, rd64_agree _ h, rd32_agree _ h]

theorem write_agree (S op : Bool) (x : Fields) {r r' : Regs} (h : Agree readsList r r') :
    Agree (resultFootprint S x) (writeResult S op x r) (writeResult S op x r') := by
  intro l hl
  have hr := result_agree S op x h
  unfold resultFootprint at hl
  unfold writeResult writeX64
  rw [hr]
  by_cases hd : x.Rd.toNat < 31
  · have hne : x.Rd.toNat ≠ 31 := by omega
    cases S <;> simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl <;>
      (try rcases hl with rfl | rfl) <;> (try subst hl) <;>
      simp [Loc.copy, hne, setNZCV, Vector.getElem_setIfInBounds, set_after]
  · have he : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
    cases S <;> simp only [hd, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, List.append_nil] at hl <;>
      (try subst hl) <;> simp [Loc.copy, he, setNZCV]

theorem execProg_reads (S op : Bool) (x : Fields) : (execProg S op x).Reads readsList := by
  unfold execProg
  split
  · exact .raise (fun _ _ _ => rfl)
  · exact .bump <| .bump <| .bump <| .setRegs (fun _ _ _ _ _ h => write_agree S op x h) .done

/-- ADD/ADDS/SUB/SUBS (shifted register) execute, as a program. -/
@[expose] def execSpec (S op : Bool) : BtiStep.ExecSpec Fields where
  prog := execProg S op
  reads := readsList
  prog_reads := execProg_reads S op
  bti_reads := readsList_bti

theorem execSpec_eq (S op : Bool) : BtiStep.ExecEq (execBody S op) (execSpec S op) := exec_eq S op


end IsaWitness.Std.Forms.AddSubShift
