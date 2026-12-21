/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.Ssbs.Wrapper
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace IsaWitness.Std.SysTable.Ssbs
open IsaWitness.Std
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem read (t : BitVec 5) (s : State) (hel : s.regs.PSTATE.EL = EL0) :
    AArch64_SysRegRead 3 3 4 2 6 t.toNat s =
      .ok () { skipState [2895, 2896] s with
        regs := Forms.AddSubShift.writeX64 t (0#51 +++ s.regs.PSTATE.SSBS +++ 0#12) s.regs } := by
  rw [wrap_read, rawRead_run]
  let v := skipState [2895, 2896] s
  have h : (Register.PSTATE.get v.regs).EL = EL0 := hel
  have body : SSBS_SysRegRead_2e7b32f98c2852d5 s.regs.PSTATE.EL 3#2 3#3 4#4 6#3 2#4 t.toNat v =
      .ok () { v with
        regs := Forms.AddSubShift.writeX64 t (0#51 +++ v.regs.PSTATE.SSBS +++ 0#12) v.regs } := by
    simp only [SSBS_SysRegRead_2e7b32f98c2852d5, Bind.bind, EStateM.bind,
      PreSail.readReg_apply, h, beq_self_eq_true, ↓reduceIte]
    exact xSetSpec t _ v
  dsimp only [Bind.bind, EStateM.bind]
  rw [body]
  dsimp only
  apply currentELTail_el0
  simp only [Forms.AddSubShift.writeX64]
  split <;> exact hel

theorem write (t : BitVec 5) (s : State) (u : Debug.UserCtx s) :
    let v := skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s
    let x := if t.toNat = 31 then 0#64 else v.regs.gpr[t.toNat]?.getD 0
    AArch64_SysRegWrite 3 3 4 2 6 t.toNat s =
      .ok () { v with regs := { v.regs with PSTATE := { v.regs.PSTATE with
        SSBS := BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 12]) } } } := by
  obtain ⟨mask, hm⟩ := pmuMask_run (bumpState 2897 s) u.el0 u.aarch64
    u.noAArch32Above u.aa64el0 u.pmuCounters
  rw [wrap_write, rawWrite_run t _ s _ mask hm]
  let v := skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s
  have hel : (Register.PSTATE.get v.regs).EL = EL0 := by
    have h : ∀ (ks : List Nat) (r : State), (skipState ks r).regs = r.regs := by
      intro ks r
      induction ks generalizing r with
      | nil => rfl
      | cons k ks ih => exact ih (bumpState k r)
    unfold v
    rw [h]
    exact u.el0
  change SSBS_SysRegWrite_9913e9eaee3498e8 s.regs.PSTATE.EL 3#2 3#3 4#4 6#3 2#4 t.toNat v = _
  simp only [SSBS_SysRegWrite_9913e9eaee3498e8, Bind.bind, EStateM.bind,
    PreSail.readReg_apply, hel, beq_self_eq_true, ↓reduceIte,
    IsaWitness.Std.Regs.x_read64_total_spec t.toNat v t.isLt, PreSail.writeReg_apply]
  rw [← hel]
  rfl

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem imm (x : BitVec 4) (s : State) :
    execute_aarch64_instrs_system_register_cpsr .PSTATEField_SSBS x s =
      .ok () { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with
        SSBS := BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 0]) } } } := by
  rfl
end IsaWitness.Std.SysTable.Ssbs
