/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.AccessDefs
public import IsaWitness.Base.Interface.TwoRun

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.TwoRun

/-- Registers controlling the sequence of draw sites on an enabled SIMD access.
The written value and the length of the zeroed tail need not agree. -/
def controls : List Loc :=
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
    .bBitVec_64 .CPACR_EL1, .pstate .SM, .pstate .nRW]

/-- Single-state closure under the three effects of a register-form step.
Readiness at the old SEE index is a separate entry condition. -/
structure Stable (S : SLab) (see : Int) (d : Fin 32) : Prop where
  occ : SInvOccIndep S.sinv
  seeReg : ∀ r, S.lab.inv r → S.lab.inv (Register.SEE.set see r)
  seeState : ∀ s, S.sinv s → S.sinv (seen see s)
  zReg : ∀ v r, S.lab.inv r → S.lab.inv (SimdReg.updateZ d v r)
  zState : ∀ v s, S.sinv s → S.sinv { s with regs := SimdReg.updateZ d v s.regs }

end IsaWitness.Release.TwoRun.Simd
