/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.CheckedStructureSingles
public import IsaWitness.Std.Cycle.Proof.CheckedStructureMultiples
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.LdstKit IsaWitness.Std.Forms.SimdStructure
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] noncomputable def formsStructureLoads : List Form :=
  formsStructureSingles ++ formsStructureMultiples

theorem checkedStructureLoads : CheckedStructure formsStructureLoads :=
  CheckedStructure.append checkedStructureSingles checkedStructureMultiples

/-- The word alone determines the allowed destinations. A failed single
structure load cannot have reached the last of its at most four targets.
Multiple structures may have finished earlier elements of the same group. -/
theorem LaneFault.wordBound {w : BitVec 32} {a : UserRegs} {u : State}
    (h : LaneFault (structureTargets w) a u) :
    let rt := target (w.extractLsb' 0 5)
    if w.getLsbD 24 then LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2] a (projRegs u)
    else LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3] a (projRegs u) := by
  dsimp only
  unfold structureTargets at h
  dsimp only at h
  split
  · rename_i pos
    rw [ite_eq_left pos] at h
    apply h.singleBound
    split <;> split <;> decide
  · rename_i neg
    rw [ite_eq_right neg] at h
    cases hm : multipleFormat (w.extractLsb' 12 4) (w.extractLsb' 10 2) (w.extractLsb' 30 1) with
    | none =>
      rw [hm] at h
      obtain ⟨pre,i,rest,eq,_⟩ := h
      have := congrArg List.length eq
      simp at this
    | some shape =>
      rw [hm] at h
      exact LaneFault.multipleBound h (multipleFormat_bound hm)

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem structureFormExit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ formsStructureLoads) :
    StructureExit (structureTargets w) (cs.prog real d.fields) sX r :=
  StructureFaultForm.exit H reach form args (checkedStructureLoads _ mem _ (H.invCanon _ _ d.inInv))

end
end IsaWitness.Std.Cycle.Proof
