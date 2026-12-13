/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.AFDB
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.AFDB
import IsaWitness.ModelIface.Arch.Translate.Defs.L2.AFDB

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem descriptorFlags_okV2 {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) {acc : AccessDescriptor} (scope : InScopeV2 s va acc c)
    (f : FaultRecord) (descriptor : BitVec 128) :
    RegsRuns (descriptorFlags w acc f descriptor) s0 (descriptorFlagsRel c acc f
        (descriptor.setWidth 64)) := by
  have proj := hyp.proj
  simp only [wpProj, Prod.mk.injEq] at proj
  obtain ⟨_, _, _, _, _, _, ha, hd, _⟩ := proj
  have ha' : (w.ha == 1#1) = c.ha := by rw [ha, hyp.facts.ha]
  have hd' : (w.hd == 1#1) = c.hd := by rw [hd, hyp.facts.hd]
  have kind : (acc.acctype == AccessType.AccessType_AT ||
      (acc.acctype == AccessType.AccessType_IC || acc.acctype == AccessType.AccessType_DC)) = false
          := by
    rcases scope.kind with hc | hc | hc | hc <;> rw [hc] <;> rfl
  have dbBit :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access descriptor 51]) == 1#1) =
        (descriptor.setWidth 64).toNat.testBit 51 := by
    rw [access128 descriptor 51 (by decide), BitVec.testBit_toNat, BitVec.getLsbD_setWidth]
    cases descriptor.getLsbD 51 <;> rfl
  intro st hst
  change Runs _ st (fun flags t => Frame st t ∧ descriptorFlagsRel _ _ _ _ flags)
  unfold descriptorFlags
  rw [ha', hd', hyp.zero.2.2.1, dbBit, kind]
  simp only [BitVec.reduceBEq, Bool.false_or, Bool.not_false, Bool.and_true]
  rw [iteBind]
  refine Runs.bind (Runs.mono (P := fun flag t => Frame st t ∧ ∃ af, afAllowed f af ∧ flag = (c.ha
      && af)) ?_ ?_)
  · by_cases haSet : c.ha = true
    · simp only [haSet, ite_true, Bool.true_and]
      exact Runs.regsRuns (afAllowed_ok f s0) hst fun flag t frame h => ⟨frame, flag, h, rfl⟩
    · have ha0 : c.ha = false := Bool.eq_false_iff.mpr haSet
      simp only [ha0, Bool.false_eq_true, ite_false, Bool.false_and]
      exact Runs.pure ⟨Frame.refl st, _, afDefault f, rfl⟩
  · intro flag t h
    obtain ⟨front, af, afOK, eq⟩ := h
    refine Runs.bind (Runs.regsRuns (dbAllowed_ok f s0) (front.1.trans hst) fun db u frame dbOK =>
        ?_)
    refine Runs.pure ⟨front.trans frame, af, db, afOK, dbOK, eq, ?_⟩
    unfold Cfg.dbmWritable
    ac_rfl

end IsaWitness.Std.Translate.Proof
end
