/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import
    IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Frames.CacheWalkFaultLeaves
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
import IsaWitness.ModelIface.Arch.Translate.Internal.Decode
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortSyndromeRuns
public meta import Lean

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4000



theorem initialWalk_level (wp : S1TTWParams) (va : BitVec 64) (regime : Regime)
    (ss : SecurityState) :
    OkAll (AArch64_S1InitialTTWState wp va regime ss)
      (fun st => st.level = AArch64_S1StartLevel wp) := by
  unfold AArch64_S1InitialTTWState
  repeat refine OkAll.bind fun _ => ?_
  exact OkAll.pure (by split <;> rfl)

-- CORE: The 64-bit table geometry bounds the starting level independently of memory.
theorem startLevel_bound (wp : S1TTWParams) (d128 : wp.d128 = 0#1)
    (low : (if wp.tgx == .TGx_64KB then 12 else 16) ≤ wp.txsz.toNat)
    (high : wp.txsz.toNat ≤ (if wp.tgx == .TGx_64KB then 47 else 48)) :
    FaultLevel (AArch64_S1StartLevel wp) := by
  unfold FaultLevel AArch64_S1StartLevel
  have t : wp.txsz.toNat < 64 := wp.txsz.isLt
  cases h : wp.tgx <;>
    simp [h, d128, TGxGranuleBits, AArch64_IASize, FINAL_LEVEL, fdiv_int,
      show (TGx.TGx_4KB == .TGx_64KB) = false from rfl,
      show (TGx.TGx_16KB == .TGx_64KB) = false from rfl,
      show (TGx.TGx_64KB == .TGx_64KB) = true from rfl] at low high ⊢ <;>
    split
  all_goals first
    | (rename_i negative; have neg : _ < (0 : Int) := of_decide_eq_true negative; omega)
    | rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega

theorem decodeTable_level (descriptor : BitVec 64) (ds : BitVec 1)
    (tgx : TGx) (level : Int) (bound : FaultLevel level) :
    OkAll (AArch64_DecodeDescriptorType descriptor 0#1 ds tgx level)
      (fun kind => kind = .DescriptorType_Table → FaultLevel (level + 1)) := by
  unfold AArch64_DecodeDescriptorType
  simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, BitVec.length]
  rw [bit_access descriptor 0 (by decide), bit_access descriptor 1 (by decide)]
  cases descriptor.getLsbD 0 <;> cases descriptor.getLsbD 1 <;>
    simp only [BitVec.ofBool_false, BitVec.ofBool_true, BitVec.reduceBEq, Bool.false_eq_true,
        ↓reduceIte]
  all_goals first
    | exact OkAll.pure (by intro h; cases h)
    | refine OkAll.assert fun _ => ?_
  · exact OkAll.bind fun _ => OkAll.pure (by split <;> intro h <;> cases h)
  · refine OkAll.pure ?_
    split
    · intro h
      cases h
    · intro _
      dsimp [FaultLevel] at *
      change ¬ (level == 3) = true at *
      simp_all only [beq_iff_eq]
      omega

/-- Successful RAM and MMIO reads return the physical memory interface's normal status. -/
theorem physRead_noFault (desc : AddressDescriptor) (size : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) :
    OkAll (PhysMemRead desc size acc ti) (fun r => r.1 = CreatePhysMemRetStatus .Fault_None) := by
  unfold PhysMemRead
  dsimp only
  split
  · exact OkAll.bind fun _ => OkAll.pure rfl
  · split
    · exact OkAll.pure rfl
    · refine OkAll.bind' (Q := fun r => ∃ value, r = .Ok value) ?_ ?_
      · simp only [ConcurrencyInterfaceV1.sail_mem_read, PreSail.sail_mem_read]
        exact OkAll.bind fun _ => OkAll.bind fun _ => OkAll.pure ⟨_, rfl⟩
      · rintro _ ⟨value, rfl⟩
        cases value
        exact OkAll.pure rfl

/-- Successful RAM and MMIO writes return the physical memory interface's normal status. -/
theorem physWrite_noFault (desc : AddressDescriptor) (size : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (data : BitVec (8 * size)) :
    OkAll (PhysMemWrite desc size acc ti data) (fun r => r = CreatePhysMemRetStatus .Fault_None) :=
        by
  unfold PhysMemWrite
  dsimp only
  split
  · exact OkAll.bind fun _ => OkAll.pure rfl
  · split
    · exact OkAll.pure rfl
    · refine OkAll.bind' (Q := fun r => ∃ value, r = .Ok value) ?_ ?_
      · simp only [ConcurrencyInterfaceV1.sail_mem_write, PreSail.sail_mem_write]
        exact OkAll.bind fun _ => OkAll.bind fun _ => OkAll.pure ⟨_, rfl⟩
      · rintro _ ⟨value, rfl⟩
        exact OkAll.pure rfl

open Lean Meta Elab Tactic in
local elab "cache_ok_all_head " head:ident : tactic => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  unless target.isAppOfArity ``OkAll 3 do throwError "expected a returned-value goal"
  let rec headOf (action : Expr) : Nat → Expr
    | 0 => action.getAppFn
    | n + 1 => match action.consumeMData.headBeta with
      | .letE _ _ value body _ => headOf (body.instantiate1 value) n
      | term => term.getAppFn
  let expected ← realizeGlobalConstNoOverloadWithInfo head
  unless (headOf target.getAppArgs[1]! 64).isConstOf expected do throwError "unexpected action head"

omit hMF in
private def PermissionReturn (initial actual : FaultRecord) : Prop :=
  actual.level = initial.level ∧ actual.access = initial.access ∧
    actual.secondstage = initial.secondstage ∧ actual.gpcf.gpf = initial.gpcf.gpf ∧
    (actual.statuscode = initial.statuscode ∨ actual.statuscode = .Fault_Permission)

private theorem permissionIte {initial lhs rhs : FaultRecord} {c : Prop} [Decidable c]
    (yes : PermissionReturn initial lhs) (no : PermissionReturn initial rhs) :
    PermissionReturn initial (if c then lhs else rhs) := by
  split <;> assumption

private theorem s1PermissionReturn (fault : FaultRecord) (regime : Regime) (st : TTWState)
    (wp : S1TTWParams) (acc : AccessDescriptor)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false) :
    OkAll (AArch64_S1CheckPermissions fault regime st wp acc) (PermissionReturn fault) := by
  unfold AArch64_S1CheckPermissions
  simp only [noFetch, Bool.false_eq_true, ↓reduceIte]
  repeat first
    | (cache_ok_all_head Bind.bind; refine OkAll.bind fun _ => ?_)
    | (cache_ok_all_head ite; apply OkAll.ite)
    | (cache_ok_all_head Pure.pure; refine OkAll.pure ?_)
    | apply permissionIte
    | exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩

theorem permission_fault_fields (fault : FaultRecord) (regime : Regime) (st : TTWState)
    (wp : S1TTWParams) (acc : AccessDescriptor) (stage : fault.secondstage = false)
    (gpc : fault.gpcf.gpf = .GPCF_None) (noFetch : (acc.acctype == .AccessType_IFETCH) = false) :
    OkAll (AArch64_S1CheckPermissions fault regime st wp acc)
      (fun f => f.level = fault.level ∧ FaultFields fault.access f
        ∧ (f.statuscode = fault.statuscode ∨ f.statuscode = .Fault_Permission)) := by
  intro s f t actual
  obtain ⟨level, access, sameStage, sameGpc, status⟩ := s1PermissionReturn fault regime st wp acc
      noFetch s f t actual
  exact ⟨level, ⟨access, sameStage.trans stage, sameGpc.trans gpc⟩, status⟩


theorem nextTable64_level (st : TTWState) (s2fs1mro : Bool) (regime : Regime)
    (wp : S1TTWParams) (descriptor : BitVec 64) (d128 : wp.d128 = 0#1) :
    OkAll (AArch64_S1NextWalkStateTable st s2fs1mro regime wp descriptor)
      (fun result => result.level = st.level + 1) := by
  unfold AArch64_S1NextWalkStateTable
  simp only [d128, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, pure_bind]
  iterate 5 (refine OkAll.bind fun _ => ?_)
  refine OkAll.bind' (Q := fun result => result.level = st.level + 1) ?_ ?_
  · apply OkAll.ite
    · exact OkAll.bind fun _ => OkAll.pure rfl
    · exact OkAll.pure rfl
  · intro result level
    iterate 2 (refine OkAll.bind fun _ => ?_)
    exact OkAll.pure (by split <;> exact level)

theorem nextLeaf64_level (st : TTWState) (s2fs1mro : Bool) (regime : Regime)
    (ss : SecurityState) (wp : S1TTWParams) (descriptor : BitVec 64) (d128 : wp.d128 = 0#1) :
    OkAll (AArch64_S1NextWalkStateLeaf st s2fs1mro regime ss wp descriptor)
      (fun result => result.level = st.level) := by
  unfold AArch64_S1NextWalkStateLeaf
  simp only [d128, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  iterate 13 (refine OkAll.bind fun _ => ?_)
  refine OkAll.bind' (Q := fun result => result.level = st.level) ?_ ?_
  · apply OkAll.ite
    · exact OkAll.pure (by split <;> rfl)
    · exact OkAll.assert fun _ => OkAll.bind fun _ => OkAll.pure (by split <;> rfl)
  · intro result level
    refine OkAll.bind' (Q := fun result => result.level = st.level) ?_ ?_
    · apply OkAll.ite
      · exact OkAll.pure level
      · apply OkAll.ite
        · exact OkAll.pure level
        · exact OkAll.assert fun _ => OkAll.pure level
    · intro final preserved
      exact OkAll.assert fun _ => OkAll.pure preserved


end IsaWitness.Std.UserView.Decode.CacheWalk
end
