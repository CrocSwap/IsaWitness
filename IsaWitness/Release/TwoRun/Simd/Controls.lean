/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.PairDefs
public import IsaWitness.Release.TwoRun.Simd.Access

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

private theorem querySites (stream : Bool) (r : Regs) :
    (enabledPlan stream r).2 =
      let sites := (if stream then 621 else 620) :: el0Sites r
      if el0A32 r then sites else if !hostAt r && el1Blocked stream r then
        sites ++ hostSites r else sites ++ hostSites r ++ el2Sites r := by
  cases h : el0A32 r <;> cases hh : (!hostAt r && el1Blocked stream r) <;>
    simp only [enabledPlan, h, hh, Bool.false_eq_true, ↓reduceIte]

private theorem activeSites (r : Regs) :
    (activePlan r).2 = if streaming r then (enabledPlan true r).2
      else if featureAt r .FEAT_SVE then (enabledPlan false r).2 else [] := by
  unfold activePlan
  split
  · rfl
  · split <;> rfl

theorem sites_agree {r t : Regs} (h : Agree controls r t) :
    accessSites r = accessSites t ∧ writeSites r = writeSites t := by
  have feat := agree_features h (by decide)
  have sm : r.PSTATE.SM = t.PSTATE.SM := agree_pstateField h .SM (by decide)
  have nrw : r.PSTATE.nRW = t.PSTATE.nRW := agree_pstateField h .nRW (by decide)
  have scr := agree_b64 h .SCR_EL3 (by decide)
  have hcr := agree_b64 h .HCR_EL2 (by decide)
  have cpa := agree_b64 h .CPACR_EL1 (by decide)
  simp only [accessSites, writeSites, activeSites, querySites, lengthSites, el0Sites,
    el0A32, secureBelow, el1Blocked, hostSites, hostAt, el2Sites, el2At, hostBits,
    el2TrapUsesFpen, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed,
    streaming, featureAt, Register.SCR_EL3, Register.HCR_EL2, Register.CPACR_EL1,
    Regs.ref_BitVec_64, feat, sm, nrw, scr, hcr, cpa]
  exact ⟨rfl, rfl⟩

end IsaWitness.Release.TwoRun.Simd
