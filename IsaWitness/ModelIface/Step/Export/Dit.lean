/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Sail.Common
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.Dit.Run
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace IsaWitness.Std.SysTable.Dit
open IsaWitness.Std
theorem topBits (x : BitVec 64) :
    let b := Sail.BitVec.extractLsb x 31 28
    Sail.BitVec.extractLsb b 3 3 = BitVec.access x 31 ∧
    Sail.BitVec.extractLsb b 2 2 = BitVec.access x 30 ∧
    Sail.BitVec.extractLsb b 1 1 = BitVec.access x 29 ∧
    Sail.BitVec.extractLsb b 0 0 = BitVec.access x 28 := by
  simp [Sail.BitVec.extractLsb, BitVec.access, getElem!_pos]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> have hi : i = 0 := by omega
  all_goals subst i; simp

variable [IsaWitness.ModelIface.Step.StepFacts]

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem skip_regs (ks : List Nat) (s : State) : (skipState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem flags (t : BitVec 5) (v : State) (el : BitVec 2)
    (hv : v.regs.PSTATE.EL = EL0) :
    let x := Forms.AddSubShift.rd64 t v.regs
    let bits := Sail.BitVec.extractLsb x 31 28
    NZCV_SysRegWrite_a24ec14709a57410 el 3#2 3#3 4#4 0#3 2#4 t.toNat v =
      .ok () { v with regs := { v.regs with PSTATE := { v.regs.PSTATE with
        N := Sail.BitVec.extractLsb bits 3 3
        Z := Sail.BitVec.extractLsb bits 2 2
        C := Sail.BitVec.extractLsb bits 1 1
        V := Sail.BitVec.extractLsb bits 0 0 } } } := by
  have h : (Register.PSTATE.get v.regs).EL = EL0 := hv
  simp only [NZCV_SysRegWrite_a24ec14709a57410, Bind.bind, EStateM.bind, PreSail.readReg_apply,
    h, beq_self_eq_true, ↓reduceIte, IsaWitness.Std.Regs.x_read64_total_spec _ _ t.isLt]
  simp only [PreSail.writeReg_apply, Forms.AddSubShift.rd64]
  simp [Register.PSTATE, hv]

theorem nzcv (t : BitVec 5) (s : State) (u : Debug.UserCtx s) :
    let v := skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s
    let x := Forms.AddSubShift.rd64 t v.regs
    let bits := Sail.BitVec.extractLsb x 31 28
    AArch64_SysRegWrite 3 3 4 2 0 t.toNat s =
      .ok () { v with regs := { v.regs with PSTATE := { v.regs.PSTATE with
        N := Sail.BitVec.extractLsb bits 3 3
        Z := Sail.BitVec.extractLsb bits 2 2
        C := Sail.BitVec.extractLsb bits 1 1
        V := Sail.BitVec.extractLsb bits 0 0 } } } := by
  obtain ⟨mask, hm⟩ := pmuMask_run (bumpState 2897 s) u.el0 u.aarch64
    u.noAArch32Above u.aa64el0 u.pmuCounters
  rw [Wrappers.nzcv_write, rawWrite_run t _ s _ mask hm]
  let v := skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s
  exact flags t v _ (by unfold v; rw [skip_regs]; exact u.el0)

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem imm (x : BitVec 4) (s : State) :
    execute_aarch64_instrs_system_register_cpsr .PSTATEField_DIT x s =
      .ok () { s with regs := { s.regs with PSTATE := { s.regs.PSTATE with
        DIT := BitVec.setWidth 1 (BitVec.join1 [BitVec.access x 0]) } } } := by
  rfl
end IsaWitness.Std.SysTable.Dit
