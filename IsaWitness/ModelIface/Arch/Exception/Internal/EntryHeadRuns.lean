/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.A64Tail
import IsaWitness.ModelIface.Arch.Exception.Internal.Irq

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Normal completion of the PSTATE and banked saves with GCS disabled. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 1000000

omit hMF in
private def switched (el : BitVec 2) (s : State) : State :=
  { s with regs := Register.PSTATE.set { s.regs.PSTATE with EL := el, nRW := 0#1, SP := 1#1 } s.regs
             }

omit hMF in
private def saved (el : BitVec 2) (ret psr : BitVec 64) (s : State) : State :=
  let u := switched el s
  { u with regs := (Regs.ref_BitVec_64 (elrOf el)).set ret ((Regs.ref_BitVec_64 (spsrOf el)).set psr
             u.regs) }

private theorem tail5_run (el : BitVec 2) (ret psr : BitVec 64) (s : State)
    (hEl : el ≠ EL0) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    tail5 el ret psr s = .ok () (saved el ret psr s) := by
  obtain e | rfl | rfl | rfl := bv2_cases el
  · exact False.elim (hEl e)
  · rw [tail5_at1, tail5At1_split]
    have hP : pst5At1 s = .ok () (switched 1#2 s) := rfl
    have hU := usingAArch32_run (switched 1#2 s) rfl h64
    simp only [bind, EStateM.bind, hP, hU]
    rfl
  · rw [tail5_at2, tail5At2_split]
    have hP : pst5At2 s = .ok () (switched 2#2 s) := rfl
    have hU := usingAArch32_run (switched 2#2 s) rfl h64
    simp only [bind, EStateM.bind, hP, hU]
    rfl
  · rw [tail5_at3, tail5At3_split]
    have hP : pst5At3 s = .ok () (switched 3#2 s) := rfl
    have hU := usingAArch32_run (switched 3#2 s) rfl h64
    simp only [bind, EStateM.bind, hP, hU]
    rfl

theorem head5_gcs_off (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (sync from32 : Bool) (vo : Int) (psr : BitVec 64) (s : State)
    (hEl : el ≠ EL0) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hGcs : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, head5 el rec ret off sync from32 vo psr s = .ok () t ∧
      t.regs.PSTATE = { s.regs.PSTATE with EL := el, nRW := 0#1, SP := 1#1 } ∧
      t.regs.FeatureImpl = s.regs.FeatureImpl := by
  have hG : gcs5 el s = .ok () s := by
    simp [gcs5, HaveGCS, hGcs, bind, EStateM.bind, pure_apply]
  have h : head5 el rec ret off sync from32 vo psr s = .ok () (saved el ret psr s) := by
    change head5 el rec ret off false from32 vo psr s = _
    simp only [head5_split, bind, EStateM.bind, hG, tail5_run el ret psr s hEl h64]
  exact ⟨_, h, rfl, rfl⟩

end IsaWitness.Std.Exception
end

