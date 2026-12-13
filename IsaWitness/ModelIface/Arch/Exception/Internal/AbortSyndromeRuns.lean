/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.AbortSyndromeRuns
import IsaWitness.ModelIface.Arch.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbtP
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # `AArch64_AbortSyndrome` runs without a model error on translation faults (census group 1,
abort rows).

`TranslationFaultShape`: the fault records the translation proof produces at EL0
(`Translate.Equiv.Agrees`:
`statuscode = k.code`, `level = l` for a walk level `l ≤ 3`, `access` the instruction's access
descriptor). Beyond
that the shape requires no granule-protection fault (`GPCF_None`, FEAT_RME off), a stage-1 fault
(`secondstage =
false`) and a non-LS64 access (`LD64B` / `ST64B` are the only `ls64` accesses). Every other field is
free, oracle
draws included.

Proof: `AArch64_AbortSyndrome` is driven with `AArch64_FaultSyndrome` opaque. It has no error leaf
on these faults.
`AArch64_FaultSyndrome` (with `EncodeLDFSC` and the `IsExternal*` / `IsSecondStage` / `IPAValid`
callees inlined)
fails only on a corrected synchronous external abort (FEAT_RAS) or an `ls64` permission fault, and
the shape rules
out both. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime IsaWitness.Std.Debug.Off

namespace IsaWitness.Std.Exception
set_option maxRecDepth 100000

/-- Satisfiability of the `fsyn_spec` premises: a stage-1, level-0 translation fault, no GPC fault,
  not LS64. -/
theorem fsyn_spec_sat : ∃ (s : State) (fault : FaultRecord) (pv d : Bool),
    0 ≤ fault.level ∧ fault.level ≤ 3 ∧ fault.secondstage = false ∧ fault.gpcf.gpf = .GPCF_None ∧
    fault.access.ls64 = false ∧ (fault.statuscode == .Fault_SyncExternal) = false := by
  refine ⟨default, { (default : FaultRecord) with
      statuscode := Fault.Fault_Translation
      level := (0 : Int)
      secondstage := false
      gpcf := { (default : FaultRecord).gpcf with gpf := GPCF.GPCF_None }
      access := { (default : FaultRecord).access with ls64 := false } },
    false, false, by decide, by decide, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
drive_interface fsyn_native, fsyn_eq, fsyn_spec : fun (s : State) (fault : FaultRecord) (pv d :
    Bool)
    (hl0 : 0 ≤ fault.level) (hl3 : fault.level ≤ 3) (hs2 : fault.secondstage = false)
    (hg : fault.gpcf.gpf = .GPCF_None) (hls : fault.access.ls64 = false)
    (hsx : (fault.statuscode == .Fault_SyncExternal) = false) =>
  AArch64_FaultSyndrome d fault pv s

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.evalOpaqueCallees "ArmFull.Functions.AArch64_FaultSyndrome" in
drive_interface absyn_native, absyn_eq, absyn_spec : fun (s : State) (exc : Exception) (fault :
    FaultRecord)
    (va : BitVec 64) (tel : BitVec 2)
    (h2 : s.regs.FeatureImpl[2] = false) (h3 : s.regs.FeatureImpl[3] = false)
    (hg : fault.gpcf.gpf = .GPCF_None) =>
  AArch64_AbortSyndrome exc fault va tel s

set_option maxHeartbeats 0 in
theorem faultSyndrome_runs (s : State) (fault : FaultRecord) (pv d : Bool) (hf :
    TranslationFaultShape fault) :
    QRE (fun _ _ => True) (AArch64_FaultSyndrome d fault pv s) := by
  rw [fsyn_spec s fault pv d hf.level0 hf.level3 hf.stage1 hf.noGpc hf.notLs64
    (by rcases hf.code with hc | hc | hc | hc | hc <;> rw [hc] <;> rfl)]
  have hls := hf.notLs64
  repeat' (first
    | apply qre_resume
    | (apply qre_dite <;> intro _) | (apply qre_ite <;> intro _)
    | (apply qre_ok; trivial))
  all_goals first
    | (exfalso; rcases hf.code with
         hc | hc | hc | hc | hc <;> simp_all (config := {decide := true}); done)
    | (rcases hf.code with hc | hc | hc | hc | hc <;> simp only [hc] <;>
        repeat' (first
          | apply qre_resume
          | (apply qre_dite <;> intro _) | (apply qre_ite <;> intro _)
          | (apply qre_ok; trivial)))
  all_goals (exfalso; simp_all (config := {decide := true}))

set_option maxHeartbeats 0 in
/-- Census basis (abort rows): on a translation fault, at a user-level AArch64 state, the abort
syndrome is built
without a model error. -/
theorem abortSyndrome_runs (exc : Exception) (fault : FaultRecord) (va : BitVec 64) (tel : BitVec 2)
    (s : State)
    (hu : Debug.UserCtx s) (hf : TranslationFaultShape fault) :
    ∃ rec t, AArch64_AbortSyndrome exc fault va tel s = .ok rec t := by
  have hq : QRE (fun _ _ => True) (AArch64_AbortSyndrome exc fault va tel s) := by
    rw [absyn_spec s exc fault va tel hu.noAArch32Above.2.1 hu.noAArch32Above.2.2 hf.noGpc]
    repeat' (first
      | (with_reducible apply qre_resume_e)
      | (apply qre_dite <;> intro _) | (with_reducible apply qre_ite <;> intro _)
      | (with_reducible apply qre_ok; trivial))
    all_goals first
      | exact qre_mono (faultSyndrome_runs _ fault _ _ hf) (fun _ _ _ => trivial)
      | (apply qre_resume
         refine qre_mono (faultSyndrome_runs _ fault _ _ hf) (fun _ _ _ => ?_)
         repeat' (first
           | (apply qre_dite <;> intro _) | (apply qre_ite <;> intro _)
           | (apply qre_ok; trivial)))
      | skip
    all_goals (exfalso; rcases hf.code with
                 hc | hc | hc | hc | hc <;> simp_all (config := {decide := true}))
  obtain ⟨rec, t, h, -⟩ := hq
  exact ⟨rec, t, h⟩

end IsaWitness.Std.Exception
