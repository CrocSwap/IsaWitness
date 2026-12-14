/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Descriptor
public import IsaWitness.ModelIface.Step.Interface.SveV1.BBase
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1.Bytes
open SimdAccess SimdLength Mem LdstKit
set_option autoImplicit false
set_option maxRecDepth 12000

variable [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [pa : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [pl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [pd : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]

omit pr pa pl pd in
theorem skipOnly (ks : List Nat) (s : State) :
    skipState ks s = { s with choiceOcc := (skipState ks s).choiceOcc } := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

omit pa pd in
theorem sizedEntry {α : Type} (f : Regs → α) (k : α → Prog) (s : State) :
    ∃ u : State, u = { s with choiceOcc := u.choiceOcc } ∧
      (readSized f k).run s = (k (f s.regs)).run u := by
  let ks := lengthSites (streaming s.regs) s.regs
  refine ⟨skipState ks s, skipOnly ks s, ?_⟩
  have regs : (skipState ks s).regs = s.regs := congrArg (·.regs) (skipOnly ks s)
  rw [show f s.regs = f (skipState ks s).regs from congrArg f regs.symm]
  unfold ks
  cases h : streaming s.regs <;>
    simp only [readSized, testRegs, pr.run_test, h, Bool.false_eq_true, ite_false, ite_true,
      pl.lengthSetup_run, pr.run_peek] <;> rfl

omit pa pl pr in
theorem descriptorEntry (store tag : Bool) (k : AccessDescriptor → Prog) (s : State) :
    ∃ a u, u = { s with choiceOcc := u.choiceOcc } ∧ ByteDescriptor a store ∧
      a.el = s.regs.PSTATE.EL ∧ a.ss = security0 s.regs ∧ a.transactional = tmeFlag s.regs ∧
      a.tagchecked = tag ∧ a.streamingsve = streaming s.regs ∧
      (accSVEProgV2 (if store then .MemOp_STORE else .MemOp_LOAD) false true tag k).run s =
        (k a).run u := by
  let op := if store then MemOp.MemOp_STORE else .MemOp_LOAD
  let a := accSVEV2 op false true tag (adDraw s) s.regs
  let u := skipState (accVectorSites s.regs) (bumpState 769 s)
  refine ⟨a,u,skipOnly _ (bumpState 769 s),?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · cases store <;> exact ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩
  · exact pd.accASIMDProg_run op false tag
      (fun d => k {d with acctype := .AccessType_SVE, contiguous := true}) s

omit pd pl in
theorem spEntry (p : Prog) (s : State) :
    ∃ u : State, u = { s with choiceOcc := u.choiceOcc } ∧
      ((spBad s.regs = false ∧ (spCheckProg p).run s = p.run u) ∨
       (spBad s.regs = true ∧ (spCheckProg p).run s = AArch64_SPAlignmentFault () u)) := by
  let ks := regime0Sites s.regs ++ [667]
  let u := skipState ks (bumpState 1352 s)
  have same : u = { s with choiceOcc := u.choiceOcc } := skipOnly ks (bumpState 1352 s)
  refine ⟨u,same,?_⟩
  have regs : u.regs = s.regs := congrArg (·.regs) same
  simp only [spCheckProg, pr.run_bump, pr.run_skip, pr.run_test]
  change (spBad s.regs = false ∧ (if spBad u.regs then _ else _) = _) ∨
    (spBad s.regs = true ∧ (if spBad u.regs then _ else _) = _)
  rw [regs]
  cases h : spBad s.regs
  · exact .inl ⟨rfl,rfl⟩
  · obtain ⟨e,t,err⟩ := pa.ae_spAlign.err u
    refine .inr ⟨rfl,?_⟩
    simp only [ite_true, pr.run_call, Call.run, Exc.run, err]
    erw [err]

omit pd pl in
theorem selectEntry (rn : BitVec 5) (active : Bool) (idle fetch : Prog) (s : State) :
    ∃ u : State, u = { s with choiceOcc := u.choiceOcc } ∧
      ((selectBase rn active idle fetch).run s = (if active then fetch else idle).run u ∨
        (rn.toNat = 31 ∧ spBad s.regs = true ∧
          (selectBase rn active idle fetch).run s = AArch64_SPAlignmentFault () u)) := by
  have check (t : State) (same : t = { s with choiceOcc := t.choiceOcc }) (p : Prog)
      (sp : rn.toNat = 31) :
      ∃ u : State, u = { s with choiceOcc := u.choiceOcc } ∧
        ((spCheckProg p).run t = p.run u ∨ (rn.toNat = 31 ∧ spBad s.regs = true ∧
         (spCheckProg p).run t = AArch64_SPAlignmentFault () u)) := by
    obtain ⟨u,eq,h⟩ := spEntry p t
    have regs : t.regs = s.regs := congrArg (·.regs) same
    refine ⟨u,eq.trans ?_,?_⟩
    · rw [same]
    · rcases h with ⟨_,h⟩ | ⟨bad,h⟩
      · exact .inl h
      · exact .inr ⟨sp,regs ▸ bad,h⟩
  cases active <;> cases he : rn.toNat == 31 <;>
    simp only [selectBase, he, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true]
  · exact ⟨s,rfl,.inl rfl⟩
  · rw [pr.run_choose]
    obtain ⟨v,hv⟩ : ∃ v, Undef.run .bool (nextLabel 514 s) (bumpState 514 s) =
        .ok v (bumpState 514 s) := ⟨_,rfl⟩
    rw [hv]
    cases v
    · exact ⟨bumpState 514 s,rfl,.inl rfl⟩
    · exact check (bumpState 514 s) rfl idle (beq_iff_eq.mp he)
  · exact ⟨s,rfl,.inl rfl⟩
  · exact check s rfl fetch (beq_iff_eq.mp he)

end IsaWitness.Std.SveV1.Bytes
