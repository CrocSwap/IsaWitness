/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SturInput
import IsaWitness.Release.TwoRun.StorePairOp
import IsaWitness.Release.TwoRun.StoreOffsetScope
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Arch.Export.WritePCallPlan
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.Stur
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section
namespace Single



private theorem scopeSeed (va : BitVec 64) (D : AccessDescriptor)
    (cfg : cfgAt (seen form (source va)) va = some config) (cfg' : cfgAt st va = some config)
    (v : va = 0 ∨ va = 4096) :
    InScope (seen form (source va)) va (acc0 va D) config where
  cfg := cfg
  el0 := rfl
  nonsecure := by
    change IsaWitness.Forms.Impl.Mem.security0 (seen form (source va)).regs = _
    have tag : (match IsaWitness.Forms.Impl.Mem.security0 (seen form (source va)).regs with
        | .SS_NonSecure => true | _ => false) = true := by
      rcases v with rfl | rfl <;> decide +kernel
    split at tag <;> first | assumption | contradiction
  kind := .inl rfl
  plain := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  s1on := by
    change runVal (AArch64_S1Enabled config.regime .AccessType_GPR)
      (seen form (source va)) = some true
    rcases v with rfl | rfl <;> decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := user.aa64el0
  noA32 := user.noAArch32Above
  curSS := rfl
  noSPE := rfl
  debugQuiet := by
    have h : runVal (AArch64_GenerateDebugExceptions ()) (seen form (source va)) = some true ∨
        runVal (AArch64_GenerateDebugExceptions ()) (seen form (source va)) = some false := by
      rcases v with rfl | rfl <;> decide +kernel
    refine ⟨?_, by rcases v with rfl | rfl <;> decide +kernel⟩
    rcases h with h | h
    · exact ⟨true, h, .inr (by rcases v with rfl | rfl <;> decide +kernel)⟩
    · exact ⟨false, h, .inl rfl⟩
  descMem := by
    intro a ha i hi
    have e : memOf (seen form (source va)) = memOf st := by
      unfold memOf
      simp only [seen,source]
    rw [e] at ha
    simp only [seen,source]
    have b := dataBacked.walkBacked va config cfg' (accessOf (acc0 va D) true) rfl a ha i hi
    simpa [Cycle.BackedRam, isMMIO, Bool.or_eq_true] using b

theorem regs (va : BitVec 64) : (initial va).regs = (seen form (source va)).regs := by
  unfold initial sturState sturStart
  rw [frontRegs, advRegs]

theorem scope0 (va : BitVec 64) (D : AccessDescriptor)
    (cfg : cfgAt (seen form (source va)) va = some config) (cfg' : cfgAt st va = some config)
    (v : va = 0 ∨ va = 4096) : InScope (initial va) va (acc0 va D) config :=
  IsaWitness.Std.Translate.Proof.inScope_same_regs_mem (scopeSeed va D cfg cfg' v) (regs va)
    (by simp only [im,seen,source])

end Single
end
end IsaWitness.Release.TwoRun.Store
