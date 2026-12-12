/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.PmevTypeStop
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.PmevCntStop
import all IsaWitness.Std.Cycle.Proof.S3SysUnalloc
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.UnallocatedSystemWrite
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import Lean

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open SysOpsW IsaWitness.Std.SimdAccess Decode
attribute [local irreducible] IsaWitness.Std.SimdAccess.el2Sites
variable {W : Footprint} {sX : State}

public theorem pmevNoOk (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (el : BitVec 2) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (hr : 8 ≤ crm.toNat) (hx : crm.toNat = 15 → op2.toNat ≠ 7) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegRead el 3#2 3#3 14#4 op2 crm t) := by
  have h0 : (crm == 0#4) = false := by simp; intro h; subst crm; exact absurd hr (by decide)
  have h2 : (crm == 2#4) = false := by simp; intro h; subst crm; exact absurd hr (by decide)
  have h3 : (crm == 3#4) = false := by simp; intro h; subst crm; exact absurd hr (by decide)
  have he : ((crm == 15#4) && (op2 == 7#3)) = false := by
    by_cases h : crm = 15#4
    · subst crm
      simp
      intro h; subst op2; exact hx rfl rfl
    · simp [h]
  simp only [AArch64_AutoGen_SysRegRead, AArch64_AutoGen_SysRegRead__seg0,
    AArch64_AutoGen_SysRegRead__seg1, h0, h2, h3, BitVec.reduceBEq, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine pmevCntStop hFp ha64 hP el op2 crm t h2 h3 he _ ?_
  simp only [AArch64_AutoGen_SysRegRead__seg3, h0, BitVec.reduceBEq, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine pmevTypeStop hFp ha64 hP el op2 crm t h0 _ ?_
  simp only [AArch64_AutoGen_SysRegRead__seg5, AArch64_AutoGen_SysRegRead__seg6,
    AArch64_AutoGen_SysRegRead__seg7, AArch64_AutoGen_SysRegRead__seg8, AArch64_AutoGen_SysRegRead__seg9,
    h0, BitVec.reduceBEq, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
  split
  · rename_i h; exact absurd h (by decide)
  change G _ _ _ _ (AArch64_UnallocatedSysRegAccess 3#2 3#3 14#4 op2 crm true t)
  intro s hs
  rw [Decode.unallocatedSysRegAccess_ordinary true _ _ _ _ _ t s (userCtx_of_strong hs.1.1)
    (Or.inr (Or.inr (by decide))) (by decide) (by decide)]
  refine ⟨by simp [AllowedExc, IsUNDEFINED], ?_⟩
  simp only [IsExceptionTaken, Bool.false_eq_true, ↓reduceIte]
  exact execW_same (by rw [BtiStep.bumpsState_regs]; rfl)
    (by rw [bumps_mem']; rfl) (by rw [bumps_tags']) hs.1.1

/-- Integer encoding interface for the outer read wrapper. -/
public theorem noOk_autoGenRead_pmev (ctx : SysRegCtx W sX) (crm op2 t : Int) (_ht : 0 ≤ t ∧ t ≤ 31)
    (hcrm : 8 ≤ crm ∧ crm ≤ 15) (hop2 : 0 ≤ op2 ∧ op2 ≤ 7) (hx : ¬ (crm = 15 ∧ op2 = 7)) :
    ∀ el : BitVec 2, G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegRead el (integer_subrange 3 1 0) (integer_subrange 3 2 0) (integer_subrange 14 3 0)
        (integer_subrange op2 2 0) (integer_subrange crm 3 0) t) := by
  have c4 : ∀ c : BitVec 4, (integer_subrange (c.toNat : Int) 3 0).toNat = c.toNat := by decide
  have c3 : ∀ c : BitVec 3, (integer_subrange (c.toNat : Int) 2 0).toNat = c.toNat := by decide
  have hc := c4 (BitVec.ofNat 4 crm.toNat)
  have ho := c3 (BitVec.ofNat 3 op2.toNat)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg (by omega)] at hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg (by omega)] at ho
  change @BitVec.toNat 4 (integer_subrange crm 3 0) = crm.toNat at hc
  change @BitVec.toNat 3 (integer_subrange op2 2 0) = op2.toNat at ho
  intro el
  exact pmevNoOk ctx.fp ctx.a64 ctx.perf el (integer_subrange op2 2 0) (integer_subrange crm 3 0) t
    (by rw [hc]; omega) (by rw [hc, ho]; omega)

end IsaWitness.Std.Cycle.Proof.SysGen
