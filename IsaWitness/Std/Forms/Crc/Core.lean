/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Crc.Polynomial
public import IsaWitness.Std.Kit.FeatureGate

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Crc

structure Operands where
  sf : BitVec 1
  sz : BitVec 2
  Rd : BitVec 5
  Rn : BitVec 5
  Rm : BitVec 5

def size (sz : BitVec 2) : Nat := 8 <<< sz.toNat
def bad (x : Operands) : Bool := (x.sf == 1#1) != (x.sz == 3#2)

def polynomial (castagnoli : Bool) : BitVec 32 :=
  integer_subrange (if castagnoli then BitVec.toNat 0x1EDC6F41#32 else BitVec.toNat 0x04C11DB7#32) 31 0

def crc {w : Nat} (castagnoli : Bool) (acc : BitVec 32) (v : BitVec w) : BitVec 32 :=
  let left := acc.reverse +++ Zeros (n := w)
  let right : BitVec (32 + w) := Sail.BitVec.castWidth (v.reverse +++ Zeros (n := 32))
  (remainder (polynomial castagnoli) (left ^^^ right)).reverse

def input (w : Nat) (reg : BitVec 5) (r : Regs) : BitVec w :=
  (rd64 reg r).extractLsb' 0 w

def result (castagnoli : Bool) (x : Operands) (r : Regs) : BitVec 64 :=
  Sail.BitVec.zeroExtend (crc castagnoli (rd32 x.Rn r) (input (size x.sz) x.Rm r)) 64

def sites : List Nat := [779, 779, 779]

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

private theorem input32 (reg : BitVec 5) (r : Regs) : input 32 reg r = rd32 reg r := by
  by_cases hz : reg.toNat = 31 <;> simp [input, rd64, rd32, hz, BitVec.extractLsb]

private theorem input64 (reg : BitVec 5) (r : Regs) : input 64 reg r = rd64 reg r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [input, BitVec.getLsbD_extractLsb', hi]

private theorem read8 (reg : BitVec 5) (s : State) :
    X_read reg.toNat 8 s = .ok (input 8 reg s.regs) s := by
  rw [x_read8_total_spec _ _ reg.isLt]
  by_cases hz : reg.toNat = 31 <;> simp [input, rd64, hz, BitVec.extractLsb]

private theorem read16 (reg : BitVec 5) (s : State) :
    X_read reg.toNat 16 s = .ok (input 16 reg s.regs) s := by
  rw [x_read16_total_spec _ _ reg.isLt]
  by_cases hz : reg.toNat = 31 <;> simp [input, rd64, hz, BitVec.extractLsb]

private theorem read32 (reg : BitVec 5) (s : State) :
    X_read reg.toNat 32 s = .ok (input 32 reg s.regs) s := by
  rw [input32]
  exact x_read32_total_spec _ _ reg.isLt

private theorem read64 (reg : BitVec 5) (s : State) :
    X_read reg.toNat 64 s = .ok (input 64 reg s.regs) s := by
  rw [input64]
  exact x_read64_total_spec _ _ reg.isLt

-- CORE: normalize the three stateful bit reversals and the polynomial remainder.
theorem execute_run (castagnoli : Bool) (w : Nat) (Rd Rn Rm : BitVec 5) (s : State)
    (hw : 0 < w) (read : X_read Rm.toNat w s = .ok (input w Rm s.regs) s) :
    execute_aarch64_instrs_integer_crc castagnoli Rd.toNat Rm.toNat Rn.toNat w s =
      .ok () { BtiStep.bumpsState sites s with
        regs := writeX64 Rd (Sail.BitVec.zeroExtend (crc castagnoli (rd32 Rn s.regs) (input w Rm s.regs)) 64) s.regs } := by
  have poly (v : BitVec (32 + w)) (p : BitVec 32) (st : State) := polynomial_run v p st (by omega)
  simp only [execute_aarch64_instrs_integer_crc, bind, EStateM.bind, Functor.map, EStateM.map, castSame,
    x_read32_total_spec _ _ Rn.isLt, read, bitReverse_run, poly, sites, BtiStep.bumpsState, List.foldl,
    polynomial, crc]
  erw [poly]
  simp only [x_write32_total_spec _ _ _ Rd.isLt]
  by_cases hd : Rd.toNat = 31 <;> simp only [writeX64, hd, ↓reduceIte, bumpState] <;> rfl

noncomputable def validBody (castagnoli : Bool) (x : Operands) : SailM Unit :=
  if bad x then sailThrow (.Error_Undefined ())
  else execute_aarch64_instrs_integer_crc castagnoli x.Rd.toNat x.Rm.toNat x.Rn.toNat (size x.sz)

noncomputable def body (castagnoli : Bool) (x : Operands) : SailM Unit :=
  FeatureGate.guard .FEAT_CRC32 (validBody castagnoli x) (sailThrow (.Error_Undefined ()))

def reads : List Loc := .field .FeatureImpl :: AddSubShift.readsList

def resultProg (castagnoli : Bool) (x : Operands) : Prog :=
  if bad x then .raise (fun _ => .Error_Undefined ())
  else GprResult.prog sites x.Rd (result castagnoli x)

def execProg (castagnoli : Bool) (x : Operands) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_CRC32) (resultProg castagnoli x) (.raise (fun _ => .Error_Undefined ()))

theorem resultProg_reads (castagnoli : Bool) (x : Operands) : (resultProg castagnoli x).Reads reads := by
  unfold resultProg
  split
  · exact .raise (fun _ _ _ => rfl)
  · apply BtiStep.bumps_reads
    refine .setRegs (fun _ _ r r' _ h => GprResult.write_agree x.Rd (result castagnoli x) ?_) .done
    have gprs : Agree AddSubShift.readsList r r' := fun l hl => h l (List.mem_cons_of_mem _ hl)
    simp only [result, input, rd32_agree _ gprs, rd64_agree _ gprs]

def execSpec {F : Type} (castagnoli : Bool) (operands : F → Operands) : BtiStep.ExecSpec F where
  prog x := execProg castagnoli (operands x)
  reads := reads
  prog_reads x := .test (fun _ _ h => FeatureGate.feature_agree _ h (by simp [reads]))
    (resultProg_reads castagnoli (operands x)) (.raise (fun _ _ _ => rfl))
  bti_reads l hl := List.mem_cons_of_mem _ (AddSubShift.readsList_bti l hl)

theorem exec_eq {F : Type} (castagnoli : Bool) (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body castagnoli (operands x)) (execSpec castagnoli operands) := by
  intro field s _
  let x := operands field
  change body castagnoli x s = (execProg castagnoli x).run s
  cases hb : featureAt s.regs .FEAT_CRC32 <;>
    simp only [body, FeatureGate.guard, execProg, Prog.run_test, hb, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · rfl
  · cases hv : bad x <;>
      simp only [validBody, resultProg, hv, Bool.false_eq_true, ↓reduceIte, GprResult.run, Prog.run_raise]
    · have sizes : size x.sz = 8 ∨ size x.sz = 16 ∨ size x.sz = 32 ∨ size x.sz = 64 := by
        rcases AddSubShift.bit2_cases x.sz with hh | hh | hh | hh <;>
          simp (config := {decide := true}) [hh, size]
      unfold result
      generalize he : size x.sz = w at sizes ⊢
      rcases sizes with rfl | rfl | rfl | rfl
      · exact execute_run _ _ _ _ _ _ (by decide) (read8 _ _)
      · exact execute_run _ _ _ _ _ _ (by decide) (read16 _ _)
      · exact execute_run _ _ _ _ _ _ (by decide) (read32 _ _)
      · exact execute_run _ _ _ _ _ _ (by decide) (read64 _ _)
    · rfl

end IsaWitness.Std.Forms.Crc
