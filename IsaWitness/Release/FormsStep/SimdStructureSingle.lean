/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.SimdStructureKit

/-! # Release.FormsStep.SimdStructureSingle: `FormData.Step` for 24 SimdStructure forms
    (D1073/D1080) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.SimdStructureSingle
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.SimdStructureKit

public theorem step_Ld1Lane : Forms.SimdStructure.Ld1Lane.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLaneNoWb.Ld1Lane.program)
    (fun x : Forms.SimdStructure.Ld1Lane.Fields => (⟨x.q, x.scale, x.s, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleLaneNoWb.Ld1Lane.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq true x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat true x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.Ld1Lane.exec, Forms.SimdStructure.Ld1Lane.program,
          Forms.SimdStructure.Ld1Lane.operands,
          SimdStructureSingleLaneNoWb.Ld1Lane.program, SimdStructureSingleLaneNoWb.Ld1Lane.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureProg_eq] <;> rfl)
    SimdStructureSingleLaneNoWb.Ld1Lane.step

public theorem step_Ld1LanePost : Forms.SimdStructure.Ld1LanePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLanePost.Ld1LanePost.program)
    (fun x : Forms.SimdStructure.Ld1LanePost.Fields => (⟨x.q, x.rm, x.scale, x.s, x.size, x.rn,
        x.rt⟩ : SimdStructureSingleLanePost.Ld1LanePost.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq true x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat true x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.Ld1LanePost.exec, Forms.SimdStructure.Ld1LanePost.program,
          Forms.SimdStructure.Ld1LanePost.operands,
          SimdStructureSingleLanePost.Ld1LanePost.program,
          SimdStructureSingleLanePost.Ld1LanePost.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLanePost.Ld1LanePost.step

public theorem step_Ld1Replicate : Forms.SimdStructure.Ld1Replicate.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleRep.Ld1Replicate.program)
    (fun x : Forms.SimdStructure.Ld1Replicate.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleRep.Ld1Replicate.Fields))
    (fun _ => rfl)
    (fun x => by
      exact singleProgN_eq 1 true x.rt x.rn none _ _
        (singleStructureFormat_eq true 3#2 x.size 0#1 x.q))
    SimdStructureSingleRep.Ld1Replicate.step

public theorem step_Ld1ReplicatePost : Forms.SimdStructure.Ld1ReplicatePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleRep.Ld1ReplicatePost.program)
    (fun x : Forms.SimdStructure.Ld1ReplicatePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleRep.Ld1ReplicatePost.Fields))
    (fun _ => rfl)
    (fun x => by
      exact singleProgN_eq 1 true x.rt x.rn (some x.rm) _ _
        (singleStructureFormat_eq true 3#2 x.size 0#1 x.q))
    SimdStructureSingleRep.Ld1ReplicatePost.step

public theorem step_Ld2Lane : Forms.SimdStructure.Ld2Lane.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLaneNoWb.Ld2Lane.program)
    (fun x : Forms.SimdStructure.Ld2Lane.Fields => (⟨x.q, x.scale, x.s, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleLaneNoWb.Ld2Lane.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq true x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat true x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.Ld2Lane.exec, Forms.SimdStructure.Ld2Lane.program,
          Forms.SimdStructure.Ld2Lane.operands,
          SimdStructureSingleLaneNoWb.Ld2Lane.program, SimdStructureSingleLaneNoWb.Ld2Lane.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLaneNoWb.Ld2Lane.step

public theorem step_Ld2LanePost : Forms.SimdStructure.Ld2LanePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLanePost.Ld2LanePost.program)
    (fun x : Forms.SimdStructure.Ld2LanePost.Fields => (⟨x.q, x.rm, x.scale, x.s, x.size, x.rn,
        x.rt⟩ : SimdStructureSingleLanePost.Ld2LanePost.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq true x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat true x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.Ld2LanePost.exec, Forms.SimdStructure.Ld2LanePost.program,
          Forms.SimdStructure.Ld2LanePost.operands,
          SimdStructureSingleLanePost.Ld2LanePost.program,
          SimdStructureSingleLanePost.Ld2LanePost.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLanePost.Ld2LanePost.step

public theorem step_Ld2Replicate : Forms.SimdStructure.Ld2Replicate.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleRep.Ld2Replicate.program)
    (fun x : Forms.SimdStructure.Ld2Replicate.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleRep.Ld2Replicate.Fields))
    (fun _ => rfl)
    (fun x => by
      exact singleProgN_eq 2 true x.rt x.rn none _ _
        (singleStructureFormat_eq true 3#2 x.size 0#1 x.q))
    SimdStructureSingleRep.Ld2Replicate.step

public theorem step_Ld2ReplicatePost : Forms.SimdStructure.Ld2ReplicatePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleRep.Ld2ReplicatePost.program)
    (fun x : Forms.SimdStructure.Ld2ReplicatePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleRep.Ld2ReplicatePost.Fields))
    (fun _ => rfl)
    (fun x => by
      exact singleProgN_eq 2 true x.rt x.rn (some x.rm) _ _
        (singleStructureFormat_eq true 3#2 x.size 0#1 x.q))
    SimdStructureSingleRep.Ld2ReplicatePost.step

public theorem step_Ld3Lane : Forms.SimdStructure.Ld3Lane.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLaneNoWb.Ld3Lane.program)
    (fun x : Forms.SimdStructure.Ld3Lane.Fields => (⟨x.q, x.scale, x.s, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleLaneNoWb.Ld3Lane.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq true x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat true x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.Ld3Lane.exec, Forms.SimdStructure.Ld3Lane.program,
          Forms.SimdStructure.Ld3Lane.operands,
          SimdStructureSingleLaneNoWb.Ld3Lane.program, SimdStructureSingleLaneNoWb.Ld3Lane.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLaneNoWb.Ld3Lane.step

public theorem step_Ld3LanePost : Forms.SimdStructure.Ld3LanePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLanePost.Ld3LanePost.program)
    (fun x : Forms.SimdStructure.Ld3LanePost.Fields => (⟨x.q, x.rm, x.scale, x.s, x.size, x.rn,
        x.rt⟩ : SimdStructureSingleLanePost.Ld3LanePost.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq true x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat true x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.Ld3LanePost.exec, Forms.SimdStructure.Ld3LanePost.program,
          Forms.SimdStructure.Ld3LanePost.operands,
          SimdStructureSingleLanePost.Ld3LanePost.program,
          SimdStructureSingleLanePost.Ld3LanePost.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLanePost.Ld3LanePost.step

public theorem step_Ld3Replicate : Forms.SimdStructure.Ld3Replicate.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleRep.Ld3Replicate.program)
    (fun x : Forms.SimdStructure.Ld3Replicate.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleRep.Ld3Replicate.Fields))
    (fun _ => rfl)
    (fun x => by
      exact singleProgN_eq 3 true x.rt x.rn none _ _
        (singleStructureFormat_eq true 3#2 x.size 0#1 x.q))
    SimdStructureSingleRep.Ld3Replicate.step

public theorem step_Ld3ReplicatePost : Forms.SimdStructure.Ld3ReplicatePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleRep.Ld3ReplicatePost.program)
    (fun x : Forms.SimdStructure.Ld3ReplicatePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleRep.Ld3ReplicatePost.Fields))
    (fun _ => rfl)
    (fun x => by
      exact singleProgN_eq 3 true x.rt x.rn (some x.rm) _ _
        (singleStructureFormat_eq true 3#2 x.size 0#1 x.q))
    SimdStructureSingleRep.Ld3ReplicatePost.step

public theorem step_Ld4Lane : Forms.SimdStructure.Ld4Lane.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLaneNoWb.Ld4Lane.program)
    (fun x : Forms.SimdStructure.Ld4Lane.Fields => (⟨x.q, x.scale, x.s, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleLaneNoWb.Ld4Lane.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq true x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat true x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.Ld4Lane.exec, Forms.SimdStructure.Ld4Lane.program,
          Forms.SimdStructure.Ld4Lane.operands,
          SimdStructureSingleLaneNoWb.Ld4Lane.program, SimdStructureSingleLaneNoWb.Ld4Lane.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLaneNoWb.Ld4Lane.step

public theorem step_Ld4LanePost : Forms.SimdStructure.Ld4LanePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLanePost.Ld4LanePost.program)
    (fun x : Forms.SimdStructure.Ld4LanePost.Fields => (⟨x.q, x.rm, x.scale, x.s, x.size, x.rn,
        x.rt⟩ : SimdStructureSingleLanePost.Ld4LanePost.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq true x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat true x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.Ld4LanePost.exec, Forms.SimdStructure.Ld4LanePost.program,
          Forms.SimdStructure.Ld4LanePost.operands,
          SimdStructureSingleLanePost.Ld4LanePost.program,
          SimdStructureSingleLanePost.Ld4LanePost.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLanePost.Ld4LanePost.step

public theorem step_Ld4Replicate : Forms.SimdStructure.Ld4Replicate.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleRep.Ld4Replicate.program)
    (fun x : Forms.SimdStructure.Ld4Replicate.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleRep.Ld4Replicate.Fields))
    (fun _ => rfl)
    (fun x => by
      exact singleProgN_eq 4 true x.rt x.rn none _ _
        (singleStructureFormat_eq true 3#2 x.size 0#1 x.q))
    SimdStructureSingleRep.Ld4Replicate.step

public theorem step_Ld4ReplicatePost : Forms.SimdStructure.Ld4ReplicatePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleRep.Ld4ReplicatePost.program)
    (fun x : Forms.SimdStructure.Ld4ReplicatePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleRep.Ld4ReplicatePost.Fields))
    (fun _ => rfl)
    (fun x => by
      exact singleProgN_eq 4 true x.rt x.rn (some x.rm) _ _
        (singleStructureFormat_eq true 3#2 x.size 0#1 x.q))
    SimdStructureSingleRep.Ld4ReplicatePost.step

public theorem step_St1Lane : Forms.SimdStructure.St1Lane.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLaneNoWb.St1Lane.program)
    (fun x : Forms.SimdStructure.St1Lane.Fields => (⟨x.q, x.scale, x.s, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleLaneNoWb.St1Lane.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq false x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat false x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.St1Lane.exec, Forms.SimdStructure.St1Lane.program,
          Forms.SimdStructure.St1Lane.operands,
          SimdStructureSingleLaneNoWb.St1Lane.program, SimdStructureSingleLaneNoWb.St1Lane.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLaneNoWb.St1Lane.step

public theorem step_St1LanePost : Forms.SimdStructure.St1LanePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLanePost.St1LanePost.program)
    (fun x : Forms.SimdStructure.St1LanePost.Fields => (⟨x.q, x.rm, x.scale, x.s, x.size, x.rn,
        x.rt⟩ : SimdStructureSingleLanePost.St1LanePost.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq false x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat false x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.St1LanePost.exec, Forms.SimdStructure.St1LanePost.program,
          Forms.SimdStructure.St1LanePost.operands,
          SimdStructureSingleLanePost.St1LanePost.program,
          SimdStructureSingleLanePost.St1LanePost.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureProg_eq] <;> rfl)
    SimdStructureSingleLanePost.St1LanePost.step

public theorem step_St2Lane : Forms.SimdStructure.St2Lane.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLaneNoWb.St2Lane.program)
    (fun x : Forms.SimdStructure.St2Lane.Fields => (⟨x.q, x.scale, x.s, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleLaneNoWb.St2Lane.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq false x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat false x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.St2Lane.exec, Forms.SimdStructure.St2Lane.program,
          Forms.SimdStructure.St2Lane.operands,
          SimdStructureSingleLaneNoWb.St2Lane.program, SimdStructureSingleLaneNoWb.St2Lane.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLaneNoWb.St2Lane.step

public theorem step_St2LanePost : Forms.SimdStructure.St2LanePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLanePost.St2LanePost.program)
    (fun x : Forms.SimdStructure.St2LanePost.Fields => (⟨x.q, x.rm, x.scale, x.s, x.size, x.rn,
        x.rt⟩ : SimdStructureSingleLanePost.St2LanePost.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq false x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat false x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.St2LanePost.exec, Forms.SimdStructure.St2LanePost.program,
          Forms.SimdStructure.St2LanePost.operands,
          SimdStructureSingleLanePost.St2LanePost.program,
          SimdStructureSingleLanePost.St2LanePost.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLanePost.St2LanePost.step

public theorem step_St3Lane : Forms.SimdStructure.St3Lane.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLaneNoWb.St3Lane.program)
    (fun x : Forms.SimdStructure.St3Lane.Fields => (⟨x.q, x.scale, x.s, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleLaneNoWb.St3Lane.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq false x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat false x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.St3Lane.exec, Forms.SimdStructure.St3Lane.program,
          Forms.SimdStructure.St3Lane.operands,
          SimdStructureSingleLaneNoWb.St3Lane.program, SimdStructureSingleLaneNoWb.St3Lane.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLaneNoWb.St3Lane.step

public theorem step_St3LanePost : Forms.SimdStructure.St3LanePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLanePost.St3LanePost.program)
    (fun x : Forms.SimdStructure.St3LanePost.Fields => (⟨x.q, x.rm, x.scale, x.s, x.size, x.rn,
        x.rt⟩ : SimdStructureSingleLanePost.St3LanePost.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq false x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat false x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.St3LanePost.exec, Forms.SimdStructure.St3LanePost.program,
          Forms.SimdStructure.St3LanePost.operands,
          SimdStructureSingleLanePost.St3LanePost.program,
          SimdStructureSingleLanePost.St3LanePost.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLanePost.St3LanePost.step

public theorem step_St4Lane : Forms.SimdStructure.St4Lane.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLaneNoWb.St4Lane.program)
    (fun x : Forms.SimdStructure.St4Lane.Fields => (⟨x.q, x.scale, x.s, x.size, x.rn, x.rt⟩ :
        SimdStructureSingleLaneNoWb.St4Lane.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq false x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat false x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.St4Lane.exec, Forms.SimdStructure.St4Lane.program,
          Forms.SimdStructure.St4Lane.operands,
          SimdStructureSingleLaneNoWb.St4Lane.program, SimdStructureSingleLaneNoWb.St4Lane.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLaneNoWb.St4Lane.step

public theorem step_St4LanePost : Forms.SimdStructure.St4LanePost.data.Step :=
  bti_eod_step (P1 := SimdStructureSingleLanePost.St4LanePost.program)
    (fun x : Forms.SimdStructure.St4LanePost.Fields => (⟨x.q, x.rm, x.scale, x.s, x.size, x.rn,
        x.rt⟩ : SimdStructureSingleLanePost.St4LanePost.Fields))
    (fun _ => rfl)
    (fun x => by
      have hf := singleStructureFormat_eq false x.scale x.size x.s x.q
      cases h : LdstKit.singleStructureFormat false x.scale x.size x.s x.q <;>
        simp only [Forms.SimdStructure.St4LanePost.exec, Forms.SimdStructure.St4LanePost.program,
          Forms.SimdStructure.St4LanePost.operands,
          SimdStructureSingleLanePost.St4LanePost.program,
          SimdStructureSingleLanePost.St4LanePost.operands,
          SimdStructureSingleDecode.singleProgN, ← hf, h, Option.map,
          singleStructureNProg_eq] <;> rfl)
    SimdStructureSingleLanePost.St4LanePost.step

end IsaWitness.Release.FormsStep.SimdStructureSingle
