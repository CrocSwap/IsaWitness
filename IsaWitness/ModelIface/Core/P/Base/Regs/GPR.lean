/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import ArmFull
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import Sail.ConcurrencyInterfaceV1

@[expose] public noncomputable section

/-! General-purpose register access in the model: exact equations for X_read / X_write at every
  index and width. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false
namespace IsaWitness.Std.Regs
theorem x_read8_spec (n : Nat) (s : State) (hn : n < 31) :
    X_read (n : Int) 8 s = .ok (BitVec.extractLsb 7 0 (s.regs.gpr[n]'hn)) s := by
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9
      ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n
      = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30
      := by omega
  rcases alternatives with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
                             | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst n
  all_goals simp [X_read, ArmFull.assert, PreSail.assert, get_R, read_gpr, readReg, PreSail.readReg,
              Register.R0, Register.R1, Register.R2, Register.R3, Register.R4, Register.R5,
              Register.R6, Register.R7, Register.R8, Register.R9, Register.R10, Register.R11,
              Register.R12, Register.R13, Register.R14, Register.R15, Register.R16, Register.R17,
              Register.R18, Register.R19, Register.R20, Register.R21, Register.R22, Register.R23,
              Register.R24, Register.R25, Register.R26, Register.R27, Register.R28, Register.R29,
              Register.R30, Sail.Int.toNatChecked, Sail.BitVec.castWidth, Sail.BitVec.extractLsb,
              BitVec.extractLsb, get, getThe, MonadStateOf.get, Functor.map, EStateM.get,
              EStateM.map] <;> rfl
theorem x_read16_spec (n : Nat) (s : State) (hn : n < 31) :
    X_read (n : Int) 16 s = .ok (BitVec.extractLsb 15 0 (s.regs.gpr[n]'hn)) s := by
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9
      ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n
      = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30
      := by omega
  rcases alternatives with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
                             | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst n
  all_goals simp [X_read, ArmFull.assert, PreSail.assert, get_R, read_gpr, readReg, PreSail.readReg,
              Register.R0, Register.R1, Register.R2, Register.R3, Register.R4, Register.R5,
              Register.R6, Register.R7, Register.R8, Register.R9, Register.R10, Register.R11,
              Register.R12, Register.R13, Register.R14, Register.R15, Register.R16, Register.R17,
              Register.R18, Register.R19, Register.R20, Register.R21, Register.R22, Register.R23,
              Register.R24, Register.R25, Register.R26, Register.R27, Register.R28, Register.R29,
              Register.R30, Sail.Int.toNatChecked, Sail.BitVec.castWidth, Sail.BitVec.extractLsb,
              BitVec.extractLsb, get, getThe, MonadStateOf.get, Functor.map, EStateM.get,
              EStateM.map] <;> rfl
theorem x_read32_spec (n : Nat) (s : State) (hn : n < 31) :
    X_read (n : Int) 32 s = .ok (BitVec.extractLsb 31 0 (s.regs.gpr[n]'hn)) s := by
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9
      ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n
      = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30
      := by omega
  rcases alternatives with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
                             | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst n
  all_goals simp [X_read, ArmFull.assert, PreSail.assert, get_R, read_gpr, readReg, PreSail.readReg,
              Register.R0, Register.R1, Register.R2, Register.R3, Register.R4, Register.R5,
              Register.R6, Register.R7, Register.R8, Register.R9, Register.R10, Register.R11,
              Register.R12, Register.R13, Register.R14, Register.R15, Register.R16, Register.R17,
              Register.R18, Register.R19, Register.R20, Register.R21, Register.R22, Register.R23,
              Register.R24, Register.R25, Register.R26, Register.R27, Register.R28, Register.R29,
              Register.R30, Sail.Int.toNatChecked, Sail.BitVec.castWidth, Sail.BitVec.extractLsb,
              BitVec.extractLsb, get, getThe, MonadStateOf.get, Functor.map, EStateM.get,
              EStateM.map] <;> rfl
theorem x_read64_spec (n : Nat) (s : State) (hn : n < 31) :
    X_read (n : Int) 64 s = .ok (s.regs.gpr[n]'hn) s := by
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9
      ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n
      = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30
      := by omega
  rcases alternatives with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
                             | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst n
  all_goals simp [X_read, ArmFull.assert, PreSail.assert, get_R, read_gpr, readReg, PreSail.readReg,
              Register.R0, Register.R1, Register.R2, Register.R3, Register.R4, Register.R5,
              Register.R6, Register.R7, Register.R8, Register.R9, Register.R10, Register.R11,
              Register.R12, Register.R13, Register.R14, Register.R15, Register.R16, Register.R17,
              Register.R18, Register.R19, Register.R20, Register.R21, Register.R22, Register.R23,
              Register.R24, Register.R25, Register.R26, Register.R27, Register.R28, Register.R29,
              Register.R30, Sail.Int.toNatChecked, Sail.BitVec.castWidth, Sail.BitVec.extractLsb,
              BitVec.extractLsb, get, getThe, MonadStateOf.get, Functor.map, EStateM.get,
              EStateM.map] <;> rfl
theorem x_read8_observe_spec (n : Nat) (s : State) (hn : n < 31) :
    X_read (n : Int) 8 s = .ok (BitVec.extractLsb 7 0 ((s.regs.gpr[n]?).getD 0)) s := by
  simpa [hn] using x_read8_spec n s hn
theorem x_read16_observe_spec (n : Nat) (s : State) (hn : n < 31) :
    X_read (n : Int) 16 s = .ok (BitVec.extractLsb 15 0 ((s.regs.gpr[n]?).getD 0)) s := by
  simpa [hn] using x_read16_spec n s hn
theorem x_read32_observe_spec (n : Nat) (s : State) (hn : n < 31) :
    X_read (n : Int) 32 s = .ok (BitVec.extractLsb 31 0 ((s.regs.gpr[n]?).getD 0)) s := by
  simpa [hn] using x_read32_spec n s hn
theorem x_read64_observe_spec (n : Nat) (s : State) (hn : n < 31) :
    X_read (n : Int) 64 s = .ok ((s.regs.gpr[n]?).getD 0) s := by
  simpa [hn] using x_read64_spec n s hn
theorem x_read8_total_spec (n : Nat) (s : State) (hn : n < 32) :
    X_read (n : Int) 8 s = .ok (if n = 31 then 0#8 else
        BitVec.extractLsb 7 0 ((s.regs.gpr[n]?).getD 0)) s := by
  by_cases hz : n = 31
  · subst n; simp [X_read, ArmFull.assert, PreSail.assert, Zeros] <;> rfl
  · simpa [hz] using x_read8_observe_spec n s (by omega)
theorem x_read16_total_spec (n : Nat) (s : State) (hn : n < 32) :
    X_read (n : Int) 16 s = .ok (if n = 31 then 0#16 else
        BitVec.extractLsb 15 0 ((s.regs.gpr[n]?).getD 0)) s := by
  by_cases hz : n = 31
  · subst n; simp [X_read, ArmFull.assert, PreSail.assert, Zeros] <;> rfl
  · simpa [hz] using x_read16_observe_spec n s (by omega)
theorem x_read32_total_spec (n : Nat) (s : State) (hn : n < 32) :
    X_read (n : Int) 32 s = .ok (if n = 31 then 0#32 else
        BitVec.extractLsb 31 0 ((s.regs.gpr[n]?).getD 0)) s := by
  by_cases hz : n = 31
  · subst n; simp [X_read, ArmFull.assert, PreSail.assert, Zeros] <;> rfl
  · simpa [hz] using x_read32_observe_spec n s (by omega)
theorem x_read64_total_spec (n : Nat) (s : State) (hn : n < 32) :
    X_read (n : Int) 64 s = .ok (if n = 31 then 0#64 else (s.regs.gpr[n]?).getD 0) s := by
  by_cases hz : n = 31
  · subst n; simp [X_read, ArmFull.assert, PreSail.assert, Zeros] <;> rfl
  · simpa [hz] using x_read64_observe_spec n s (by omega)
theorem x_write32_spec (n : Nat) (v : BitVec 32) (s : State) (hn : n < 31) :
    X_set (n : Int) 32 v s = .ok ()
      {s with regs := {s.regs with gpr := s.regs.gpr.set n (Sail.BitVec.zeroExtend v 64) hn}} := by
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9
      ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n
      = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30
      := by omega
  rcases alternatives with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
                             | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst n
  all_goals simp [X_set, ArmFull.assert, PreSail.assert, set_R, write_gpr, writeReg,
              PreSail.writeReg, Register.R0, Register.R1, Register.R2, Register.R3, Register.R4,
              Register.R5, Register.R6, Register.R7, Register.R8, Register.R9, Register.R10,
              Register.R11, Register.R12, Register.R13, Register.R14, Register.R15, Register.R16,
              Register.R17, Register.R18, Register.R19, Register.R20, Register.R21, Register.R22,
              Register.R23, Register.R24, Register.R25, Register.R26, Register.R27, Register.R28,
              Register.R29, Register.R30, Sail.Int.toNatChecked, Sail.BitVec.zeroExtend, modify,
              modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] <;> rfl
theorem x_write64_spec (n : Nat) (v : BitVec 64) (s : State) (hn : n < 31) :
    X_set (n : Int) 64 v s = .ok ()
      {s with regs := {s.regs with gpr := s.regs.gpr.set n (v) hn}} := by
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9
      ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n
      = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30
      := by omega
  rcases alternatives with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
                             | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst n
  all_goals simp [X_set, ArmFull.assert, PreSail.assert, set_R, write_gpr, writeReg,
              PreSail.writeReg, Register.R0, Register.R1, Register.R2, Register.R3, Register.R4,
              Register.R5, Register.R6, Register.R7, Register.R8, Register.R9, Register.R10,
              Register.R11, Register.R12, Register.R13, Register.R14, Register.R15, Register.R16,
              Register.R17, Register.R18, Register.R19, Register.R20, Register.R21, Register.R22,
              Register.R23, Register.R24, Register.R25, Register.R26, Register.R27, Register.R28,
              Register.R29, Register.R30, Sail.Int.toNatChecked, Sail.BitVec.zeroExtend, modify,
              modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] <;> rfl
theorem x_write32_total_spec (n : Nat) (v : BitVec 32) (s : State) (hn : n < 32) :
    X_set (n : Int) 32 v s = .ok () (if n = 31 then s else
      {s with regs := {s.regs with gpr := s.regs.gpr.setIfInBounds n (Sail.BitVec.zeroExtend v
          64)}}) := by
  by_cases hz : n = 31
  · subst n; simp [X_set, ArmFull.assert, PreSail.assert] <;> rfl
  · have hbank : n < 31 := by omega
    simpa [hz, Vector.setIfInBounds, Vector.set, Array.setIfInBounds, hbank] using x_write32_spec n
        v s hbank
theorem x_write64_total_spec (n : Nat) (v : BitVec 64) (s : State) (hn : n < 32) :
    X_set (n : Int) 64 v s = .ok () (if n = 31 then s else
      {s with regs := {s.regs with gpr := s.regs.gpr.setIfInBounds n (v)}}) := by
  by_cases hz : n = 31
  · subst n; simp [X_set, ArmFull.assert, PreSail.assert] <;> rfl
  · have hbank : n < 31 := by omega
    simpa [hz, Vector.setIfInBounds, Vector.set, Array.setIfInBounds, hbank] using x_write64_spec n
        v s hbank
end IsaWitness.Std.Regs
