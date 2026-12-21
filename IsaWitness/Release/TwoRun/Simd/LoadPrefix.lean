/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.TwoRun.Simd.LoadDefs
public import IsaWitness.Release.TwoRun.Simd.Access

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.LdstKit

theorem descriptor_regs (s : State) : (descriptorStart s).regs = s.regs :=
  BtiStep.bumpsState_regs _ _

private theorem base_run (rn : BitVec 5) (s : State) (h : rn.toNat = 31 → spBad s.regs = false)
    (k : BitVec 64 → Prog) :
    (baseProg rn k).run s =
      (k (if rn.toNat = 31 then s.regs.SP_EL0 else Forms.AddSubShift.rd64 rn s.regs)).run
        (if rn.toNat = 31 then spCheckState s else s) := by
  by_cases he : rn.toNat = 31
  · simp only [baseProg, he, ↓reduceIte, spCheckProg, Prog.run_bump, Prog.run_skip,
      Prog.run_test, skipState_regs, show ∀ n u, (bumpState n u).regs = u.regs from
        fun _ _ => rfl, h he, Bool.false_eq_true, Prog.run_peek, skipState_append, spCheckState]
    rfl
  · simp only [baseProg, he, ↓reduceIte, Prog.run_peek]

theorem prefix_run (rn : BitVec 5) (s : State) (h : FPAccess s.regs)
    (ha : rn.toNat = 31 → spBad s.regs = false)
    (k : AccessDescriptor → BitVec 64 → Prog) :
    (checkFpen (.bump 4612 (.bump 4613
      (Mem.accASIMDProg .MemOp_LOAD false (rn.toNat != 31)
        (fun a => baseProg rn (k a)))))).run s =
    (k (loadDescriptor rn s)
      (if rn.toNat = 31 then s.regs.SP_EL0 else Forms.AddSubShift.rd64 rn s.regs)).run
      (readStart rn s) := by
  rw [fpen_run _ _ h, Prog.run_bump, Prog.run_bump]
  change (Mem.accASIMDProg _ _ _ _).run (descriptorStart s) = _
  rw [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts.accASIMDProg_run, descriptor_regs]
  have hr : (skipState (Mem.accVectorSites s.regs) (bumpState 769 (descriptorStart s))).regs =
      s.regs := (skipState_regs _ _).trans (descriptor_regs s)
  rw [base_run rn _ (by rw [hr]; exact ha), hr]
  rfl

end IsaWitness.Release.TwoRun.Simd
