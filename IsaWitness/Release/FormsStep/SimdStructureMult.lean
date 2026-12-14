/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.SimdStructureKit

/-! # Release.FormsStep.SimdStructureMult: `FormData.Step` for 16 SimdStructure forms (D1073/D1080)
    -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.SimdStructureMult
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.SimdStructureKit

public theorem step_Ld1 : Forms.SimdStructure.Ld1.data.Step :=
  bti_eod_step (P1 := SimdStructureMultNoWb.Ld1.program)
    (fun x : Forms.SimdStructure.Ld1.Fields => (⟨x.q, x.opHigh, x.opLow, x.size, x.rn, x.rt⟩ :
        SimdStructureMultNoWb.Ld1.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multipleProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultNoWb.Ld1.step

public theorem step_Ld1MultiplePost : Forms.SimdStructure.Ld1MultiplePost.data.Step :=
  bti_eod_step (P1 := SimdStructureMultPost.Ld1MultiplePost.program)
    (fun x : Forms.SimdStructure.Ld1MultiplePost.Fields => (⟨x.q, x.rm, x.opHigh, x.opLow, x.size,
        x.rn, x.rt⟩ : SimdStructureMultPost.Ld1MultiplePost.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multiplePostProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultPost.Ld1MultiplePost.step

public theorem step_Ld2 : Forms.SimdStructure.Ld2.data.Step :=
  bti_eod_step (P1 := SimdStructureMultNoWb.Ld2.program)
    (fun x : Forms.SimdStructure.Ld2.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureMultNoWb.Ld2.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multipleProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultNoWb.Ld2.step

public theorem step_Ld2MultiplePost : Forms.SimdStructure.Ld2MultiplePost.data.Step :=
  bti_eod_step (P1 := SimdStructureMultPost.Ld2MultiplePost.program)
    (fun x : Forms.SimdStructure.Ld2MultiplePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureMultPost.Ld2MultiplePost.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multiplePostProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultPost.Ld2MultiplePost.step

public theorem step_Ld3 : Forms.SimdStructure.Ld3.data.Step :=
  bti_eod_step (P1 := SimdStructureMultNoWb.Ld3.program)
    (fun x : Forms.SimdStructure.Ld3.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureMultNoWb.Ld3.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multipleProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultNoWb.Ld3.step

public theorem step_Ld3MultiplePost : Forms.SimdStructure.Ld3MultiplePost.data.Step :=
  bti_eod_step (P1 := SimdStructureMultPost.Ld3MultiplePost.program)
    (fun x : Forms.SimdStructure.Ld3MultiplePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureMultPost.Ld3MultiplePost.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multiplePostProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultPost.Ld3MultiplePost.step

public theorem step_Ld4 : Forms.SimdStructure.Ld4.data.Step :=
  bti_eod_step (P1 := SimdStructureMultNoWb.Ld4.program)
    (fun x : Forms.SimdStructure.Ld4.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureMultNoWb.Ld4.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multipleProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultNoWb.Ld4.step

public theorem step_Ld4MultiplePost : Forms.SimdStructure.Ld4MultiplePost.data.Step :=
  bti_eod_step (P1 := SimdStructureMultPost.Ld4MultiplePost.program)
    (fun x : Forms.SimdStructure.Ld4MultiplePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureMultPost.Ld4MultiplePost.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multiplePostProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultPost.Ld4MultiplePost.step

public theorem step_St1 : Forms.SimdStructure.St1.data.Step :=
  bti_eod_step (P1 := SimdStructureMultNoWb.St1.program)
    (fun x : Forms.SimdStructure.St1.Fields => (⟨x.q, x.opHigh, x.opLow, x.size, x.rn, x.rt⟩ :
        SimdStructureMultNoWb.St1.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multipleProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultNoWb.St1.step

public theorem step_St1MultiplePost : Forms.SimdStructure.St1MultiplePost.data.Step :=
  bti_eod_step (P1 := SimdStructureMultPost.St1MultiplePost.program)
    (fun x : Forms.SimdStructure.St1MultiplePost.Fields => (⟨x.q, x.rm, x.opHigh, x.opLow, x.size,
        x.rn, x.rt⟩ : SimdStructureMultPost.St1MultiplePost.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multiplePostStoreProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultPost.St1MultiplePost.step

public theorem step_St2 : Forms.SimdStructure.St2.data.Step :=
  bti_eod_step (P1 := SimdStructureMultNoWb.St2.program)
    (fun x : Forms.SimdStructure.St2.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureMultNoWb.St2.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multipleProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultNoWb.St2.step

public theorem step_St2MultiplePost : Forms.SimdStructure.St2MultiplePost.data.Step :=
  bti_eod_step (P1 := SimdStructureMultPost.St2MultiplePost.program)
    (fun x : Forms.SimdStructure.St2MultiplePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureMultPost.St2MultiplePost.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multiplePostStoreProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultPost.St2MultiplePost.step

public theorem step_St3 : Forms.SimdStructure.St3.data.Step :=
  bti_eod_step (P1 := SimdStructureMultNoWb.St3.program)
    (fun x : Forms.SimdStructure.St3.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureMultNoWb.St3.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multipleProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultNoWb.St3.step

public theorem step_St3MultiplePost : Forms.SimdStructure.St3MultiplePost.data.Step :=
  bti_eod_step (P1 := SimdStructureMultPost.St3MultiplePost.program)
    (fun x : Forms.SimdStructure.St3MultiplePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureMultPost.St3MultiplePost.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multiplePostStoreProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultPost.St3MultiplePost.step

public theorem step_St4 : Forms.SimdStructure.St4.data.Step :=
  bti_eod_step (P1 := SimdStructureMultNoWb.St4.program)
    (fun x : Forms.SimdStructure.St4.Fields => (⟨x.q, x.size, x.rn, x.rt⟩ :
        SimdStructureMultNoWb.St4.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multipleProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultNoWb.St4.step

public theorem step_St4MultiplePost : Forms.SimdStructure.St4MultiplePost.data.Step :=
  bti_eod_step (P1 := SimdStructureMultPost.St4MultiplePost.program)
    (fun x : Forms.SimdStructure.St4MultiplePost.Fields => (⟨x.q, x.rm, x.size, x.rn, x.rt⟩ :
        SimdStructureMultPost.St4MultiplePost.Fields))
    (fun _ => rfl)
    (fun x => by
      apply multiplePostStoreProg_eq
      exact multipleFormat_eq _ _ _)
    SimdStructureMultPost.St4MultiplePost.step

end IsaWitness.Release.FormsStep.SimdStructureMult
