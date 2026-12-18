/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6L5CProjections
public import IsaWitness.Release.Export.S3HypFullGBundles
public import IsaWitness.Release.Export.SvebSiteMem
public import IsaWitness.Release.Export.IscSealWitnessV2Sys
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.D2049.RatCarrier
public import IsaWitness.ModelIface.Step.Export.S3DataAbort
public import IsaWitness.ModelIface.Step.Export.S3Undef
public import IsaWitness.Release.Export.LdpRes
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
@[expose] public noncomputable section
set_option autoImplicit false
/-!
# `Release.Export.D2049.IrqwDalKit`: the D2049 witness for `L6L5CProjections.dataAbort_level`

At `IscSealWitness.stS`'s execute state (the S3 start bundle's reach, SEE-set registers, the
`ExecW` of `SvebM1b.site_mem`): a stage-1 translation fault record of a GPR load
(`Fault_Translation`, level 3, stage 1, no GPC fault, not LS64) and its actual `AArch64_Abort`
run from that state (`S3DataAbort.dataAbort_take`).
-/
namespace IsaWitness.Release.Export.D2049.IrqwDalKit
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.IscSealWitness IsaWitness.Export
open IsaWitness.Release.Export.S3HypFullGBundles Sail ArmFull
open IsaWitness.Release.Export.SveV1Closed

attribute [local instance] modelFacts_ForArch modelFacts_Add_PairReads step_S3Undef step_StepFacts

/-- The access of the witness fault: a GPR load, not LS64. -/
def acc0 : AccessDescriptor :=
  { (default : AccessDescriptor) with
    acctype := AccessType.AccessType_GPR
    ls64 := false }

/-- The witness fault: a stage-1 level-3 translation fault of `acc0`, no GPC fault. -/
def fault0 : FaultRecord :=
  { (default : FaultRecord) with
    statuscode := Fault.Fault_Translation
    access := acc0
    level := 3
    secondstage := false
    gpcf := { (default : GPCFRecord) with gpf := GPCF.GPCF_None } }

theorem shape0 : IsaWitness.Std.Exception.TranslationFaultShape fault0 :=
  ⟨Or.inl rfl, by decide, by decide, rfl, rfl, rfl⟩

/-- D2049 joint witness of: L6L5CProjections.dataAbort_level. -/
theorem w_dataAbort_level :
    And IsaWitness.ModelIface.ModelFacts.ForArch
      (And IsaWitness.ModelIface.Step.StepFacts
        (And IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open
          (And IsaWitness.ModelIface.Arch.L6EntryVlow.Facts
            (And IsaWitness.ModelIface.Arch.L6EntryFlags.Facts
              (Exists fun {sX} =>
                Exists fun {u} =>
                  And (IsaWitness.Std.Cycle.Proof.ExecW sX u)
                    (Exists fun va =>
                      Exists fun acc =>
                        And (Eq (ArmFull.instBEqAccessType.beq acc.acctype
                      ArmFull.AccessType.AccessType_IFETCH) Bool.false)
                          (Exists fun fault =>
                            Exists fun before =>
                              Exists fun t =>
                                And (IsaWitness.Std.Exception.TranslationFaultShape fault)
                                  (And (Eq fault.access acc)
                                    (And (Eq before.regs u.regs)
                                      (Eq (ArmFull.Functions.AArch64_Abort va fault before)
                                        (EStateM.Result.error
                                          (Sail.Error.User
                                        (ArmFull.exception.Error_ExceptionTaken Unit.unit))
                                      t))))))))))) := by
  letI := IsaWitness.Release.Export.D2049.RatCarrier.ratReal
  haveI := IsaWitness.Release.Export.D2049.RatCarrier.ratLaws
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, hcyc, -, r⟩ := stSBundle Rat
  have H := B.H
  rw [seeReset_stS] at H r
  obtain ⟨-, -, eS, -, -⟩ := IsaWitness.Release.Export.SvebM1b.site_mem 0 H r
  have hEW := eS.1.1
  have frame := hEW.2.1
  have not16 : (Register.SEE.set 0 sX.regs).«__ThisInstrEnc» ≠ .__T16 := by
    rw [frame.2]; intro e; cases e
  obtain ⟨el, rec, entry, tE, -, -, -, -, -, -, -, -, hab, -⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.Facts.dataAbort_take
      { sX with regs := Register.SEE.set 0 sX.regs } { sX with regs := Register.SEE.set 0 sX.regs }
      0#64 fault0 hEW.1 frame.1.1 frame.1.2.1 frame.1.2.2 not16 rfl shape0 rfl
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, hEW,
    0#64, acc0, rfl, fault0, _, tE, shape0, rfl, rfl, hab⟩

end IsaWitness.Release.Export.D2049.IrqwDalKit
