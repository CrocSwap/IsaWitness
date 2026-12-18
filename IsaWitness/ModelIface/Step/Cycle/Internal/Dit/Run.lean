/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.Dit.Wrapper
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace IsaWitness.Std.SysTable.Dit
open IsaWitness.Std
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem read (t : BitVec 5) (s : State) (hel : s.regs.PSTATE.EL = EL0) :
    AArch64_SysRegRead 3 3 4 2 5 t.toNat s =
      .ok () { skipState [2895, 2896] s with
        regs := Forms.AddSubShift.writeX64 t (0#39 +++ s.regs.PSTATE.DIT +++ 0#24) s.regs } := by
  rw [wrap_read, rawRead_run]
  let v := skipState [2895, 2896] s
  have h : (Register.PSTATE.get v.regs).EL = EL0 := hel
  have body : DIT_SysRegRead_80b5d608e76aa495 s.regs.PSTATE.EL 3#2 3#3 4#4 5#3 2#4 t.toNat v =
      .ok () { v with
        regs := Forms.AddSubShift.writeX64 t (0#39 +++ v.regs.PSTATE.DIT +++ 0#24) v.regs } := by
    simp only [DIT_SysRegRead_80b5d608e76aa495, Bind.bind, EStateM.bind,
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
    AArch64_SysRegWrite 3 3 4 2 5 t.toNat s =
      .ok () { v with regs := { v.regs with PSTATE := { v.regs.PSTATE with
        DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 24]) } } } := by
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
  change DIT_SysRegWrite_cb82290c1722296d s.regs.PSTATE.EL 3#2 3#3 4#4 5#3 2#4 t.toNat v = _
  simp only [DIT_SysRegWrite_cb82290c1722296d, Bind.bind, EStateM.bind,
    PreSail.readReg_apply, hel, beq_self_eq_true, ↓reduceIte,
    IsaWitness.Std.Regs.x_read64_total_spec t.toNat v t.isLt, PreSail.writeReg_apply]
  rw [← hel]
  rfl
end IsaWitness.Std.SysTable.Dit
