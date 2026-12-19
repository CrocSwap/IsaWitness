/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecAluShiftR
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu
import IsaWitness.ModelIface.Core.Export.LawfulReal
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.AluWord
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
attribute [local instance] SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Release.TwoRun (decodeExecute_spair_of_srule_R)

theorem decodeInput : ∃ (_er : Event → Event) (real : Type), Exists fun [SailReal real] =>
    Step.StepFacts ∧ ∃ (L : Lab) (I R : State → Prop) (S' : SLab)
    (form : Form) (Fields : Type)
    (encode : Fields → BitVec 32) (x : Fields), Loc.field ._PC ∈ L.pub ∧
    (∀ s, I s → R s → UserReady form s) ∧
    (∀ s, I s → haltedAt s.regs = false) ∧
    (∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .error e t → False) ∧
    (∀ (pc : Int) (s s' : State), UserReady form s → UserReady form s' →
      SLow ⟨L, I⟩ s s' → SPairAt _er ⟨L, I⟩ S' (fun _ _ => True)
        (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
        (__DecodeA64 (real := real) pc (encode x)) s s') := by
  obtain ⟨R, inst, laws⟩ := Core.Export.lawfulReal
  letI := inst
  letI := laws
  let L : Lab := ⟨[.field ._PC], fun _ => True, fun _ => True⟩
  let x : Impl.Forms.AddSubShift.Fields := ⟨1, 0, 2, 0, 1, 0⟩
  have ready : UserReady Impl.Forms.AddSubShift.Add.form start :=
    (aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2
  have ok (pc : Int) := addShift_decode_ok (real := R) x rfl pc ready
    (btiFault_of_btype mappedAlu.1.2.2.1)
  refine ⟨id, R, inst, inferInstance, L, fun s => s = start, fun s => s = start,
    ⟨L, fun _ => True⟩, Impl.Forms.AddSubShift.Add.form, Impl.Forms.AddSubShift.Fields,
    Impl.Forms.AddSubShift.Add.data.encode, x, List.mem_singleton_self _,
    fun _ h _ => h ▸ ready, fun _ h => h ▸ (aluBase_stepInv 0).halt start mappedAlu.1, ?_, ?_⟩
  · rintro pc s e t rfl _ he
    obtain ⟨u, hu⟩ := ok pc
    rw [hu] at he
    contradiction
  · rintro pc s s' _ _ ⟨_, rfl, rfl⟩
    obtain ⟨t, ht⟩ := ok pc
    unfold SPairAt
    rw [ht]
    have obs : SameObs id start t start t := by
      have he : start.events.toList = [] := rfl
      exact ⟨t.events.toList, t.events.toList, by rw [he]; exact (List.nil_append _).symm,
        by rw [he]; exact (List.nil_append _).symm, rfl⟩
    refine ⟨trivial, obs, ⟨?_, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩, trivial, trivial⟩
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl

end IsaWitness.Release.Export.InstructionFacts.TwoRun
