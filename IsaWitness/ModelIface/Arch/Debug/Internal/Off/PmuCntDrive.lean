/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Pmu
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuFrames
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCntDriveNo
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCntDriveZero
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCntDriveOther

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

-- The driver first branches on feature 232 and then on these security bits.
-- Evaluate each subtree in its own module and reassemble the same decision tree.
private abbrev cntSecZero (s : State) : Prop :=
  (Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 ArmFull.Bank_BitVec_64.SCR_EL3) 62 62 +++
      if s.regs.FeatureImpl[7] = true ∧ s.regs.FeatureImpl[117] = false then 1#1
      else
        if s.regs.FeatureImpl[7] = false then 0#1
        else Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 ArmFull.Bank_BitVec_64.SCR_EL3) 0 0) =
    0#2

private theorem cntCases {α : Type} {x y z : α} {p : Prop} [Decidable p]
    (pos : p → x = y) (neg : ¬ p → x = z) :
    x = if p then y else z := by
  split
  · exact pos ‹_›
  · exact neg ‹_›

def cnt_native (s : State) :=
  if _h : s.regs.FeatureImpl[232] = true then
    if _h : cntSecZero s then cntZero_native s else cntOther_native s
  else cnt232No_native s

theorem cnt_eq (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (h1 : s.regs.FeatureImpl[1] = false) (h2 : s.regs.FeatureImpl[2] = false)
    (h3 : s.regs.FeatureImpl[3] = false) (h4 : s.regs.FeatureImpl[4] = true)
    (h202 : s.regs.FeatureImpl[202] = true) :
    CountPMUEvents 32 s = cnt_native s := by
  unfold cnt_native
  apply cntCases
  · intro h
    apply cntCases
    · intro hsec
      exact cntZero_eq s hel h1 h2 h3 h4 h202 h hsec
    · intro hsec
      exact cntOther_eq s hel h2 h3 h4 h202 h hsec
  · intro h
    have hno : s.regs.FeatureImpl[232] = false := Bool.eq_false_iff.mpr h
    exact cnt232No_eq s hel h1 h2 h3 h4 h202 hno

-- Splice the branch equation’s RHS into cnt_spec without unfolding the native
-- or copying its generated expression. The proof below checks each branch.
open Lean Meta Elab Term in
local elab "pmu_rhs " t:term : term => do
  let e ← elabTerm t none
  forallTelescope (← inferType e) fun _ body => do
    let some (_, _, rhs) := body.eq? | throwError "expected PMU equation"
    return rhs

set_option maxHeartbeats 4000000 in
theorem cnt_spec (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (h1 : s.regs.FeatureImpl[1] = false) (h2 : s.regs.FeatureImpl[2] = false)
    (h3 : s.regs.FeatureImpl[3] = false) (h4 : s.regs.FeatureImpl[4] = true)
    (h202 : s.regs.FeatureImpl[202] = true) :
    CountPMUEvents 32 s =
      if s.regs.FeatureImpl[232] = true then
        if (Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 ArmFull.Bank_BitVec_64.SCR_EL3) 62 62 +++
              if s.regs.FeatureImpl[7] = true ∧ ¬s.regs.FeatureImpl[117] = true then 1#1
              else
                if s.regs.FeatureImpl[7] = true then
                  Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 ArmFull.Bank_BitVec_64.SCR_EL3) 0 0
                else 0#1) =
            0#2 then
          pmu_rhs (cntZero_spec s hel h1 h2 h3 h4 h202)
        else pmu_rhs (cntOther_spec s hel h2 h3 h4 h202)
      else pmu_rhs (cnt232No_spec s hel h1 h2 h3 h4 h202) := by
  apply cntCases
  · intro h
    apply cntCases
    · intro hsec
      have hs : cntSecZero s := by
        simpa only [cntSecZero, ← Bool.not_eq_true, ite_not] using hsec
      exact cntZero_spec s hel h1 h2 h3 h4 h202 h hs
    · intro hsec
      have hs : ¬ cntSecZero s := by
        simpa only [cntSecZero, ← Bool.not_eq_true, ite_not] using hsec
      exact cntOther_spec s hel h2 h3 h4 h202 h hs
  · intro h
    have hno : s.regs.FeatureImpl[232] = false := Bool.eq_false_iff.mpr h
    exact cnt232No_spec s hel h1 h2 h3 h4 h202 hno

end IsaWitness.Std.Debug.Off
