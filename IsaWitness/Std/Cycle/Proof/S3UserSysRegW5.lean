/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.Proof.S3WriteFpSee
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Kit.Debug.Internal.SysTablePmu
import all IsaWitness.Std.Kit.Debug.Internal.SysTablePmu
public import IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Model.Run
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Base.Regs.GPR


/-! # S3 user system registers: `AArch64_SysRegWrite` at EL0, register case 5 (split of S3UserSysReg, cleanup 4.2) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section
theorem sysRegWrite_eq_case5 (t : BitVec 5) (s : IsaWitness.Std.State)
    (hU : Debug.UserCtx s) :
    ∃ s' : IsaWitness.Std.State,
      s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags ∧
      AArch64_SysRegWrite 3 3 0 0 7 t.toNat s =
        AArch64_AutoGen_SysRegWrite EL0 3#2 3#3 0#4 7#3 0#4 t.toNat s' := by
  obtain ⟨v1, hv1⟩ := undef_pure .int trivial (nextLabel 2897 s) (bumpState 2897 s)
  simp only [Undef.run] at hv1
  have hBump1 : (bumpState 2897 s).regs = s.regs := rfl
  have hRead1 : X_read t.toNat 64 (bumpState 2897 s) =
      .ok (if t.toNat = 31 then 0#64 else s.regs.gpr[t.toNat]?.getD 0) (bumpState 2897 s) :=
    IsaWitness.Std.Regs.x_read64_total_spec t.toNat (bumpState 2897 s) t.isLt
  obtain ⟨mask, hPmu⟩ := SysTable.pmuMask_run (bumpState 2897 s) hU.el0 hU.aarch64 hU.noAArch32Above hU.aa64el0 hU.pmuCounters
  let sPmu := skipState (SysTable.pmuMaskSites (bumpState 2897 s).regs) (bumpState 2897 s)
  have ⟨hPmuRegs, hPmuMem, hPmuTags⟩ := skipState_same (SysTable.pmuMaskSites (bumpState 2897 s).regs) (bumpState 2897 s)
  obtain ⟨v2, hv2⟩ := undef_pure (.bits 64) trivial (nextLabel 2898 sPmu) (bumpState 2898 sPmu)
  obtain ⟨v3, hv3⟩ := undef_pure .bool trivial (nextLabel 2899 (bumpState 2898 sPmu)) (bumpState 2899 (bumpState 2898 sPmu))
  simp only [Undef.run, undefined_bitvector_at, undefined_bool_at, sPmu] at hv2 hv3
  -- the post-draw state as an opaque variable: the kernel never unfolds the `bumpState`/`skipState` chain
  obtain ⟨s', hs'⟩ : ∃ x : IsaWitness.Std.State,
      bumpState 2899 (bumpState 2898 (skipState (SysTable.pmuMaskSites (bumpState 2897 s).regs) (bumpState 2897 s))) = x :=
    ⟨_, rfl⟩
  have hS'Regs : s'.regs = s.regs := by subst hs'; exact hPmuRegs.trans hBump1
  have hS'Mem : s'.mem = s.mem := by subst hs'; exact hPmuMem
  have hS'Tags : s'.tags = s.tags := by subst hs'; exact hPmuTags
  have hRead2 : X_read t.toNat 64 s' =
      .ok (if t.toNat = 31 then 0#64 else s.regs.gpr[t.toNat]?.getD 0) s' := by
    rw [IsaWitness.Std.Regs.x_read64_total_spec t.toNat s' t.isLt, hS'Regs]
  have hEl0' : s'.regs.PSTATE.EL = EL0 := by rw [hS'Regs]; exact hU.el0
  have hv3' := hv3.trans (congrArg (EStateM.Result.ok v3) hs')
  refine ⟨s', hS'Regs, hS'Mem, hS'Tags, ?_⟩
  have close : ∀ (bop0 : BitVec 2) (bop1 : BitVec 3) (bcrn : BitVec 4) (bop2 : BitVec 3) (bcrm : BitVec 4),
      bop0 = integer_subrange 3 1 0 → bop1 = integer_subrange 3 2 0 →
      bcrn = integer_subrange 0 3 0 → bop2 = integer_subrange 7 2 0 →
      bcrm = integer_subrange 0 3 0 →
      AArch64_SysRegWrite 3 3 0 0 7 t.toNat s =
        AArch64_AutoGen_SysRegWrite EL0 bop0 bop1 bcrn bop2 bcrm t.toNat s' := by
    rintro bop0 bop1 bcrn bop2 bcrm rfl rfl rfl rfl rfl
    unfold AArch64_SysRegWrite
    -- the autogen write stays an opaque function: the kernel never unfolds it in the rewrites below
    generalize AArch64_AutoGen_SysRegWrite = G
    simp only [Int.reduceBEq, Int.reduceSub, Int.reduceAdd,
      show (Sail.BitVec.castWidth (m := 3) (integer_subrange 0 3 1)) = 0#3 from rfl,
      BitVec.reduceBEq, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    simp only [sailME_bind_if, sailME_run_bind_lift,
      bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
    simp only [sailME_run_if, sailME_run_bind_lift, sailME_run_pure, sailM_bind_pure_unit]
    -- in four steps: one combined `simp only` here costs 66 s of kernel type checking (cleanup 4.2)
    simp only [bind, EStateM.bind, occLabel_run, undefined_int_at, hv1, hRead1, hPmu,
      undefined_bitvector_at, undefined_bool_at, hv2]
    simp only [hv3']
    simp only [hRead2]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [bind_readReg_PSTATE]
    exact congrArg (fun e => G e _ _ _ _ _ _ s') hEl0'
  exact close 3#2 3#3 0#4 7#3 0#4 rfl rfl rfl rfl rfl

end

end IsaWitness.Std.Cycle.Proof
