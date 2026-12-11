/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.GprResult.Defs
import all IsaWitness.Std.Kit.GprResult.Defs
public import IsaWitness.Std.Kit.AddSubShift.Core.Defs

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.AddSubShift (readsList readsList_bti writeX64 set_back set_after)
set_option autoImplicit false

namespace IsaWitness.Std.GprResult

-- CORE: the register-31 discard and the other 31 single-register updates are framed.
theorem frames (dst : BitVec 5) (value : Regs → BitVec 64) :
    (footprint dst).Frames (fun r => writeX64 dst (value r) r) := by
  intro r
  by_cases h : dst.toNat < 31
  · have hn : dst.toNat ≠ 31 := by omega
    simp [footprint, h, writeX64, hn, Footprint.restore, Loc.copy, set_back]
  · have he : dst.toNat = 31 := by have := dst.isLt; omega
    simp [footprint, writeX64, he, Footprint.restore]

theorem write_agree (dst : BitVec 5) (value : Regs → BitVec 64) {r r' : Regs}
    (eqValue : value r = value r') :
    Agree (footprint dst) (writeX64 dst (value r) r) (writeX64 dst (value r') r') := by
  intro l hl
  unfold footprint at hl
  split at hl
  · have hn : dst.toNat ≠ 31 := by omega
    simp only [List.mem_singleton] at hl
    subst l
    simp [writeX64, Loc.copy, hn, eqValue, set_after]
  · simp at hl

@[expose]
def prog (draws : List Nat) (dst : BitVec 5) (value : Regs → BitVec 64) : Prog :=
  BtiStep.bumps draws <|
    .setRegs (fun _ r => writeX64 dst (value r) r) (footprint dst) (fun _ => frames dst value) .done

theorem run (draws : List Nat) (dst : BitVec 5) (value : Regs → BitVec 64) (s : State) :
    (prog draws dst value).run s =
      .ok () { BtiStep.bumpsState draws s with regs := writeX64 dst (value s.regs) s.regs } := by
  simp only [prog, BtiStep.run_bumps, Prog.run_setRegs, Prog.run_done, BtiStep.bumpsState_regs]

@[expose]
def execSpec {F : Type} (draws : F → List Nat) (dst : F → BitVec 5) (value : F → Regs → BitVec 64)
    (congrValue : ∀ x r r', Agree readsList r r' → value x r = value x r') : BtiStep.ExecSpec F where
  prog x := prog (draws x) (dst x) (value x)
  reads := readsList
  prog_reads x := BtiStep.bumps_reads _ _ <|
    .setRegs (fun _ _ r r' _ h => write_agree (dst x) (value x) (congrValue x r r' h)) .done
  bti_reads := readsList_bti

end IsaWitness.Std.GprResult
