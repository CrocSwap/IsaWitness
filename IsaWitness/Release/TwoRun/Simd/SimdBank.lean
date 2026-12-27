/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Model.BtiStep
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Model.Run
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Model.SimdAccess

/-! The low 128 bits of each Z register form the Advanced SIMD bank.
No assertion about higher scalable bits is needed for the base PCS. -/
@[expose] public noncomputable section
namespace IsaWitness.Std.Simd
open IsaWitness.Std
open Sail ArmFull
set_option autoImplicit false

export IsaWitness.Release.Export.TwoRunSimdSteps (Bank bank bumpsMem)

def read (v : Bank) (r : BitVec 5) : BitVec 128 := v r.toFin

def put (v : Bank) (r : BitVec 5) (x : BitVec 128) : Bank :=
  fun i => if i = r.toFin then x else v i

@[simp] theorem read_put (v : Bank) (r : BitVec 5) (x : BitVec 128) :
    read (put v r x) r = x := by simp [read, put]

theorem read_other (v : Bank) {r j : BitVec 5} (ne : j ≠ r) (x : BitVec 128) :
    read (put v r x) j = read v j := by
  have h : j.toFin ≠ r.toFin := fun e => ne (BitVec.eq_of_toNat_eq (congrArg Fin.val e))
  exact ite_eq_right h

def lane (width : Nat) (x : BitVec 128) (i : Fin (128 / width)) : BitVec width :=
  x.extractLsb' (width * i.val) width

open IsaWitness.Std.SimdAccess

/-- Bit 31 (FA64) of a streaming mode control register. -/
def fa64 (b : Bank_BitVec_64) (r : Regs) : Bool := (r.bank_BitVec_64 b).extractLsb 31 31 != 0#1

/-- EL0 can execute Advanced SIMD and FP instructions: no exception level traps them, and the processor is not in
streaming mode, or all A64 instructions are allowed there (FA64). -/
structure Enabled (s : State) : Prop where
  el1 : hostAt s.regs = false → el1FpenDisabled s.regs = false
  el2 : el2At s.regs = true → el2TrapUsesFpen s.regs = true → el2TrapFpenDisabled s.regs = false
  tfp : el2At s.regs = true → el2TrapUsesFpen s.regs = false → el2TrapTfp s.regs = false
  el3 : (hasEL3 s.regs && el3TrapEnabled s.regs) = false
  full : streaming s.regs = true → featureAt s.regs .FEAT_SME_FA64 = true ∧
    (hostAt s.regs || fa64 .SMCR_EL1 s.regs) = true ∧
    (!(el2At s.regs && !fa64 .SMCR_EL2 s.regs)) = true ∧
    (!hasEL3 s.regs || fa64 .SMCR_EL3 s.regs) = true

theorem Enabled.of_regs {s t : State} (h : Enabled s) (eq : t.regs = s.regs) : Enabled t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [eq]
  · exact h.el1
  · exact h.el2
  · exact h.tfp
  · exact h.el3
  · exact h.full

/-- It is the condition under which the model's own check lets the instruction run. -/
theorem enabled_iff_access (s : State) : Enabled s ↔ IsaWitness.Release.TwoRun.Simd.Access s.regs := by
  have last (a b c d : Bool) : (!(a && !b) && !(c && !d)) = true ↔ (!(a && !b)) = true ∧ (!c || d) = true := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  constructor
  · intro h
    exact ⟨⟨h.el1, h.el2, h.tfp, h.el3⟩, fun hs => ⟨(h.full hs).1, (h.full hs).2.1, (last _ _ _ _).mpr (h.full hs).2.2⟩⟩
  · intro h
    exact ⟨h.el1, h.el2, h.tfp, h.el3, fun hs => ⟨(h.fa64 hs).1, (h.fa64 hs).2.1, (last _ _ _ _).mp (h.fa64 hs).2.2⟩⟩

open IsaWitness.Release.Export in
theorem Enabled.checkFpen {s : State} (h : Enabled s) (p : Prog) :
    ∃ u, (SimdAccess.checkFpen p).run s = p.run u ∧ u.regs = s.regs ∧ u.mem = s.mem :=
  TwoRunSimdSteps.fpen_run_eq p s ((enabled_iff_access s).mp h)

open IsaWitness.Release.Export in
theorem Enabled.checkAdvSimd {s : State} (h : Enabled s) (p : Prog) :
    ∃ u, (SimdAccess.checkAdvSimd p).run s = p.run u ∧ u.regs = s.regs ∧ u.mem = s.mem :=
  ⟨_, TwoRunSimdSteps.checkAccess p s ((enabled_iff_access s).mp h), TwoRunSimdSteps.afterAccess s⟩

theorem Enabled.see {s : State} (h : Enabled s) (m : State) (k : Int)
    (e : m.regs = Register.SEE.set k s.regs) : Enabled m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · exact h.el1
  · exact h.el2
  · exact h.tfp
  · exact h.el3
  · exact h.full

end IsaWitness.Std.Simd
end
