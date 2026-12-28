/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.CallRun

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts IsaWitness.Release.Export.Faults

namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

theorem ls64_nonSvcCalls {inv : InventoryWitnesses} {s sF sX : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {drawn : __InstrEnc × BitVec 32}
    {d : DecodedForm inv} (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s sF sX drawn w) {k : CallKind}
    (hk : k ∈ [CallKind.load64B, .store64B, .store64BRet]) (mem : k ∈ d.witness.effects.calls) :
    NonSvcCalls (censusWritesFp d.witness) [k] sX := by
  have facts := s3V2Facts_of_remaining fullInstance rfl
  have leaves := s3V2Leaves_of_remaining
  have census := facts.census_enc_v2 inv s c acc H d.form d.witness d.inInv
  have ls := census.2.2.2.2 k hk mem
  have hfix := (facts.reachExec_execInv H reach).2.2.2
  have disabled : featureAt s.regs .FEAT_LS64 ≠ true := by
    intro on
    have h := H.ls64Out on d.form ls
    rw [d.inInv] at h
    cases h
  intro α a u h hi hq
  have same (f : Feature) : featureAt u.regs f = featureAt s.regs f :=
    (leaves.execInvW_featureAt_eq hi f).trans (by simp only [featureAt, hfix])
  have hk' : a.kind ∈ [CallKind.load64B, .store64B, .store64BRet] :=
    (List.mem_singleton.mp h) ▸ hk
  cases a with
  | mem op =>
    cases op with
    | load64B _ _ | store64B _ _ _ =>
      have on : featureAt u.regs .FEAT_LS64 = true := hq.scope
      exact absurd ((same _).symm.trans on) disabled
    | store64BRet _ _ _ =>
      have on : featureAt u.regs .FEAT_LS64_V = true ∨
          featureAt u.regs .FEAT_LS64_ACCDATA = true := hq.scope
      rw [same, same] at on
      exact absurd (H.ls64Dep on) disabled
    | _ => simp [Call.kind, Mem.Call.kind] at hk'
  | sys op => cases op <;> simp [Call.kind] at hk'
  | userSys op => cases op <;> simp [Call.kind] at hk'
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk'
  | _ => simp [Call.kind] at hk'

end IsaWitness.Release.Export.SvcOnly
