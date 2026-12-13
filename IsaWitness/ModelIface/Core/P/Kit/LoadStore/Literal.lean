/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Literal.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Literal.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Effects

@[expose] public section

/-! # LOAD/STORE kit: PC-relative literal loads

`execute_aarch64_instrs_memory_literal_general` for a general-register load (LDR, LDRSW literal):
the address is
`PC + offset`, one draw (4462), the access descriptor, the read of `n` bytes, the register write
(`X_set t 64` of the
sign-extended value, or `X_set t (8n)`), and the SPE tail. No base register, no alignment check, no
writeback. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem toNatChecked_mul8 (n : Nat) : Sail.Int.toNatChecked ((n : Int) * 8) = n * 8 := by
  unfold Sail.Int.toNatChecked
  rw [if_pos (by omega)]
  omega

/-- `X_set` at a width that is 32 only up to evaluation (`v`'s type mentions it, so it cannot be
  rewritten). -/
theorem xset32_w (w : Nat) (hw : w = 32) (n : Nat) (v : BitVec w) (s : State) (hn : n < 32) :
    X_set (n : Int) w v s = .ok () (if n = 31 then s else
      {s with regs := {s.regs with gpr := s.regs.gpr.setIfInBounds n (Sail.BitVec.zeroExtend v
          64)}}) := by
  subst hw
  exact IsaWitness.Std.Regs.x_write32_total_spec n v s hn

theorem xset64_w (w : Nat) (hw : w = 64) (n : Nat) (v : BitVec w) (s : State) (hn : n < 32) :
    X_set (n : Int) w v s = .ok () (if n = 31 then s else
      {s with regs := {s.regs with gpr := s.regs.gpr.setIfInBounds n (Sail.BitVec.castWidth v)}}) :=
          by
  subst hw
  exact IsaWitness.Std.Regs.x_write64_total_spec n v s hn

theorem litLoad_run (n : Nat) (signed : Bool) (hn : (n = 4 ∧ signed = true) ∨ (n = 4 ∧ signed =
    false) ∨
      (n = 8 ∧ signed = false)) (Rt : BitVec 5) (offset : BitVec 64) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_literal_general .MemOp_LOAD false offset signed n Rt.toNat false s
        =
      (litProg n signed Rt offset).run s := by
  unfold execute_aarch64_instrs_memory_literal_general
  simp only [litProg, Prog.run_peek, Prog.run_bump, accGPRProg_run]
  refine (bind_okS (x := PC_read ()) (a := s.regs._PC) (s' := s) rfl).trans ?_
  refine (bind_dead _ _ s (bumpState 4462 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := bumpState 4462 s)
      rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false (s.regs.PSTATE.EL != EL0) false
    (bumpState 4462 s) hm.el0 hm.noAArch32Above hm.aa64el0 hm.securityEncoding hm.nRW)).trans ?_
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  rw [hp]
  generalize accGPR0 MemOp.MemOp_LOAD false false false (adDraw (bumpState 4462 s)) (bumpState 4462
      s).regs = acc
  generalize skipState (accSites (bumpState 4462 s).regs) (bumpState 769 (bumpState 4462 s)) = t
  have hRt := Rt.isLt
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_map_left, Prog.run_call, Call.run,
      Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i v s' hres
      simp (config := { decide := true }) only [hres, setX, Prog.run_setRegs, litVal, ↓reduceIte,
        Bool.false_eq_true]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind]
      first
        | rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ hRt]
        | rw [xset32_w _ ((toNatChecked_mul8 _).trans rfl) _ _ _ hRt]
        | rw [xset64_w _ ((toNatChecked_mul8 _).trans rfl) _ _ _ hRt]
      simp only []
      rw [speTail_run]
      congr 1
      split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte]
          <;> rfl
    · rename_i e s' hres
      simp only [hres]

theorem litProg_reads (n : Nat) (signed : Bool) (Rt : BitVec 5) (offset : BitVec 64) :
    (litProg n signed Rt offset).Reads ldstReads :=
  .peek (fun _ _ h => IsaWitness.Std.agree_PC h (ldstReads_bti _ (by simp [btiReads]))) fun _ =>
    .bump (accGPRProg_reads _ _ _ fun _ =>
        .call (fun _ _ _ => rfl) fun _ => setX_reads _ _ speTail_reads)

theorem litProg_fx (n : Nat) (signed : Bool) (Rt : BitVec 5) (offset : BitVec 64) :
    Fx (litProg n signed Rt offset) :=
  peek_fx fun _ =>
      bump_fx (accGPRProg_fx _ _ _ _ fun _ => readCall_fx _ _ _ fun _ => setX_fx Rt _ speTail_fx)

theorem litProg_noRaise (n : Nat) (signed : Bool) (Rt : BitVec 5) (offset : BitVec 64) :
    (litProg n signed Rt offset).NoRaise :=
  .peek fun _ =>
      .bump (accGPRProg_noRaise _ _ _ _ fun _ => .call fun _ => setX_noRaise _ _ speTail_noRaise)

end

end IsaWitness.Std.LdstKit

