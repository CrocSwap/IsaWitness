/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Spe
public noncomputable section
/-!
# D2731: `OrigPost` for all 10 in-scope `CreateAccDesc*` builders
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

set_option Elab.async false
set_option maxRecDepth 100000

#rs_direct_range ArmFull.Functions.NewAccDesc 0 1000

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Builders

theorem rs_undef_acc (n : Nat) :
    RegsSame (do (undefined_AccessDescriptor (← occLabel n) ()) : M AccessDescriptor) :=
  rs_bind _ _ (rs_occ n) (fun l => RSDirect.ArmFull.Functions.undefined_AccessDescriptor l ())

theorem haveTME_false {s u t : State} {m : Mem} {b : Bool}
    (hu : OEL0 s m u) (h : (HaveTME () : M Bool) u = .ok b t) : b = false := by
  unfold HaveTME IsFeatureImplemented at h
  cases h
  have hfe : featureAt u.regs .FEAT_TME = featureAt s.regs .FEAT_TME := by
    simp only [featureAt, hu.2.2.1.feat]
  show featureAt u.regs .FEAT_TME = false
  rw [hfe, hu.1.noTME]

theorem inStreamingMode_false {s u t : State} {m : Mem} {b : Bool}
    (hu : OEL0 s m u) (h : (InStreamingMode () : M Bool) u = .ok b t) : b = false ∧ t.regs = u.regs := by
  unfold InStreamingMode at h
  obtain ⟨w, v, hw, hk⟩ := ok_bind h
  have hw0 : w = false ∧ v = u := by
    unfold HaveSME IsFeatureImplemented at hw
    cases hw
    have hfe : featureAt u.regs .FEAT_SME = false := by
      rw [featureAt, ← hu.2.2.1.feat]; exact hu.1.noSME
    exact ⟨hfe, rfl⟩
  rcases hw0 with ⟨rfl, rfl⟩
  cases hk
  exact ⟨rfl, rfl⟩

theorem tme_branch_false {s u t : State} {m : Mem} {b : Bool}
    (hu : OEL0 s m u)
    (h : (do
      if (← do HaveTME ()) then
        let w ← readReg Register.TSTATE
        pure (w.depth >b 0)
      else pure false : M Bool) u = .ok b t) : b = false := by
  obtain ⟨w, v, hw, hk⟩ := ok_bind h
  have hw0 := haveTME_false hu hw
  subst hw0
  cases hk; rfl

theorem newAccDesc_post (acctype : AccessType) {s u t : State} {m : Mem} {a : AccessDescriptor}
    (hu : OEL0 s m u) (h : NewAccDesc acctype u = .ok a t) :
    a.acctype = acctype ∧ a.el = EL0 ∧ a.ss = SecurityState.SS_NonSecure ∧
    a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
    a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false ∧ t.regs = u.regs := by
  have hrt : t.regs = u.regs := rs_ok (RSDirect.ArmFull.Functions.NewAccDesc acctype) h
  unfold NewAccDesc at h
  obtain ⟨_, v1, h1, h⟩ := ok_bind h
  have hr1 := rs_ok (rs_undef_acc 769) h1
  obtain ⟨w0, v2, h2, h⟩ := ok_bind h
  cases h2
  obtain ⟨w1, v3, h3, h⟩ := ok_bind h
  cases h3
  obtain ⟨w2, v4, h4, h⟩ := ok_bind h
  have hregs1 : OriginRegsEq s.regs v1.regs := originRegsEq_of_regs hr1 hu.2.2.1
  have hw0 : (Register.PSTATE.get v1.regs).EL = EL0 := by
    show v1.regs.PSTATE.EL = 0#2
    rw [hr1]; exact oel0_el hu
  have hw2 : w2 = SecurityState.SS_NonSecure := by
    have h1el : (Register.PSTATE.get v1.regs).EL = EL0 := hw0
    rw [h1el] at h4
    exact hu.1.secStateEL0 v1 hregs1 w2 v4 h4
  obtain ⟨w3, v5, h5, h⟩ := ok_bind h
  cases h
  exact ⟨rfl, hw0, hw2, rfl, rfl, rfl, rfl, rfl, rfl, hrt⟩

theorem accInScopeB_of_fields {a : AccessDescriptor}
    (h1 : a.el = EL0) (h2 : a.ss = SecurityState.SS_NonSecure)
    (h3 : translateKindB a.acctype = true) (h4 : a.transactional = false)
    (h5 : a.nonfault = false) (h6 : a.firstfault = false)
    (h7 : a.ls64 = false) (h8 : a.tagaccess = false) (h9 : a.a32lsmd = false) :
    accInScopeB a = true := by
  simp [accInScopeB, h1, h2, h3, h4, h5, h6, h7, h8, h9]; rfl

theorem CreateAccDescIFetch (u : Unit) :
    OrigPost (ArmFull.Functions.CreateAccDescIFetch u : M AccessDescriptor)
      (fun a => accReadOrFetchNFB a = true) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescIFetch at h
  obtain ⟨h1, h2, h3, h4, _, _, h7, h8, h9, _⟩ := newAccDesc_post .AccessType_IFETCH hu h
  simp [accReadOrFetchNFB, accInScopeNFB', translateKindB, h1, h2, h3, h4, h7, h8, h9]; exact ⟨rfl, Or.inl (Or.inl rfl)⟩

theorem CreateAccDescAtomicOp (modop : MemAtomicOp) (acquire release tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescAtomicOp modop acquire release tagchecked : M AccessDescriptor)
      (fun a => accDataWriteB a = true) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescAtomicOp at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_GPR hu h1
  obtain ⟨tx, v2, h2, h⟩ := ok_bind h
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu1 h2
  cases h
  simp only [accDataWriteB, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨accInScopeB_of_fields ha2 ha3 (by rw [ha1]; rfl) htx ha5 ha6 ha7 ha8 ha9,
    by show (ad.acctype == .AccessType_IFETCH) = false; rw [ha1]; rfl⟩, trivial⟩

theorem CreateAccDescLDAcqPC (tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescLDAcqPC tagchecked : M AccessDescriptor)
      (fun a => accDataReadB a = true) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescLDAcqPC at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_GPR hu h1
  obtain ⟨tx, v2, h2, h⟩ := ok_bind h
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu1 h2
  cases h
  simp only [accDataReadB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
  exact ⟨⟨accInScopeB_of_fields ha2 ha3 (by rw [ha1]; rfl) htx ha5 ha6 ha7 ha8 ha9,
    by show (ad.acctype == .AccessType_IFETCH) = false; rw [ha1]; rfl⟩, Or.inl trivial⟩

theorem memop_post_of_fields {a : AccessDescriptor} {memop : MemOp}
    (h1 : a.el = EL0) (h2 : a.ss = SecurityState.SS_NonSecure)
    (h3 : translateKindB a.acctype = true) (hni : (a.acctype == .AccessType_IFETCH) = false)
    (h4 : a.transactional = false) (h5 : a.nonfault = false) (h6 : a.firstfault = false)
    (h7 : a.ls64 = false) (h8 : a.tagaccess = false) (h9 : a.a32lsmd = false)
    (hread : a.read = (memop == .MemOp_LOAD)) (hwrite : a.write = (memop == .MemOp_STORE)) :
    accInScopeB a = true ∧ (memop = .MemOp_LOAD → accDataReadB a = true) ∧
      (memop = .MemOp_STORE → accDataWriteB a = true) := by
  have his := accInScopeB_of_fields h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨his, fun hl => ?_, fun hs => ?_⟩
  · subst hl; simp [accDataReadB, his, hni, hread]; left; rfl
  · subst hs; simp [accDataWriteB, his, hni, hwrite]; rfl

theorem CreateAccDescGPR (memop : MemOp) (nontemporal privileged tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescGPR memop nontemporal privileged tagchecked : M AccessDescriptor)
      (fun a => accInScopeB a = true ∧ (memop = .MemOp_LOAD → accDataReadB a = true) ∧
        (memop = .MemOp_STORE → accDataWriteB a = true)) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescGPR at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, _, ha3, _, ha5, ha6, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_GPR hu h1
  obtain ⟨el', v2, h2, h⟩ := ok_bind h
  have ⟨hel', hr2⟩ : el' = EL0 ∧ v2.regs = v1.regs := by
    cases privileged
    · cases h2; exact ⟨rfl, rfl⟩
    · obtain ⟨ps, _, h2a, h2b⟩ := ok_bind h2
      cases h2a; cases h2b
      exact ⟨by show v1.regs.PSTATE.EL = 0#2; rw [hr1]; exact oel0_el hu, rfl⟩
  obtain ⟨tx, v3, h3, h⟩ := ok_bind h
  have hu2 : OEL0 s m v2 := ⟨hu.1, hu.2.1, originRegsEq_of_regs (hr2.trans hr1) hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu2 h3
  cases h
  exact memop_post_of_fields hel' ha3 (by rw [ha1]; rfl)
    (by show (ad.acctype == .AccessType_IFETCH) = false; rw [ha1]; rfl)
    htx ha5 ha6 ha7 ha8 ha9 rfl rfl

theorem CreateAccDescExLDST (memop : MemOp) (acqrel tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescExLDST memop acqrel tagchecked : M AccessDescriptor)
      (fun a => accInScopeB a = true ∧ (memop = .MemOp_LOAD → accDataReadB a = true) ∧
        (memop = .MemOp_STORE → accDataWriteB a = true)) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescExLDST at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_GPR hu h1
  obtain ⟨tx, v2, h2, h⟩ := ok_bind h
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu1 h2
  cases h
  exact memop_post_of_fields ha2 ha3 (by rw [ha1]; rfl)
    (by show (ad.acctype == .AccessType_IFETCH) = false; rw [ha1]; rfl)
    htx ha5 ha6 ha7 ha8 ha9 rfl rfl

theorem CreateAccDescAcqRel (memop : MemOp) (tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescAcqRel memop tagchecked : M AccessDescriptor)
      (fun a => accInScopeB a = true ∧ (memop = .MemOp_LOAD → accDataReadB a = true) ∧
        (memop = .MemOp_STORE → accDataWriteB a = true)) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescAcqRel at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_GPR hu h1
  obtain ⟨tx, v2, h2, h⟩ := ok_bind h
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu1 h2
  cases h
  exact memop_post_of_fields ha2 ha3 (by rw [ha1]; rfl)
    (by show (ad.acctype == .AccessType_IFETCH) = false; rw [ha1]; rfl)
    htx ha5 ha6 ha7 ha8 ha9 rfl rfl

theorem CreateAccDescLOR (memop : MemOp) (tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescLOR memop tagchecked : M AccessDescriptor)
      (fun a => accInScopeB a = true ∧ (memop = .MemOp_LOAD → accDataReadB a = true) ∧
        (memop = .MemOp_STORE → accDataWriteB a = true)) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescLOR at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_GPR hu h1
  obtain ⟨tx, v2, h2, h⟩ := ok_bind h
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu1 h2
  cases h
  exact memop_post_of_fields ha2 ha3 (by rw [ha1]; rfl)
    (by show (ad.acctype == .AccessType_IFETCH) = false; rw [ha1]; rfl)
    htx ha5 ha6 ha7 ha8 ha9 rfl rfl

theorem CreateAccDescASIMD (memop : MemOp) (nontemporal tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescASIMD memop nontemporal tagchecked : M AccessDescriptor)
      (fun a => accInScopeB a = true ∧ (memop = .MemOp_LOAD → accDataReadB a = true) ∧
        (memop = .MemOp_STORE → accDataWriteB a = true)) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescASIMD at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_ASIMD hu h1
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  obtain ⟨sm, v2, h2, h⟩ := ok_bind h
  obtain ⟨rfl, hr2⟩ := inStreamingMode_false hu1 h2
  obtain ⟨w2, v3, h3, h⟩ := ok_bind h
  dsimp only [Bool.false_eq_true, ite_false] at h3
  cases h3
  dsimp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨tx, v4, h4, h⟩ := ok_bind h
  have hu2 : OEL0 s m v2 := ⟨hu.1, hu.2.1, originRegsEq_of_regs (hr2.trans hr1) hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu2 h4
  cases h
  exact memop_post_of_fields ha2 ha3 (by rw [ha1]; rfl)
    (by show (ad.acctype == .AccessType_IFETCH) = false; rw [ha1]; rfl)
    htx ha5 ha6 ha7 ha8 ha9 rfl rfl

theorem CreateAccDescASIMDAcqRel (memop : MemOp) (tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescASIMDAcqRel memop tagchecked : M AccessDescriptor)
      (fun a => accInScopeB a = true ∧ (memop = .MemOp_LOAD → accDataReadB a = true) ∧
        (memop = .MemOp_STORE → accDataWriteB a = true)) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescASIMDAcqRel at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_ASIMD hu h1
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  obtain ⟨sm, v2, h2, h⟩ := ok_bind h
  obtain ⟨rfl, hr2⟩ := inStreamingMode_false hu1 h2
  obtain ⟨w2, v3, h3, h⟩ := ok_bind h
  dsimp only [Bool.false_eq_true, ite_false] at h3
  cases h3
  dsimp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨tx, v4, h4, h⟩ := ok_bind h
  have hu2 : OEL0 s m v2 := ⟨hu.1, hu.2.1, originRegsEq_of_regs (hr2.trans hr1) hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu2 h4
  cases h
  exact memop_post_of_fields ha2 ha3 (by rw [ha1]; rfl)
    (by show (ad.acctype == .AccessType_IFETCH) = false; rw [ha1]; rfl)
    htx ha5 ha6 ha7 ha8 ha9 rfl rfl

theorem CreateAccDescSVE (memop : MemOp) (nontemporal contiguous tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescSVE memop nontemporal contiguous tagchecked : M AccessDescriptor)
      (fun a => accInScopeB a = true ∧ (memop = .MemOp_LOAD → accDataReadB a = true) ∧
        (memop = .MemOp_STORE → accDataWriteB a = true)) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescSVE at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_SVE hu h1
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  obtain ⟨sm, v2, h2, h⟩ := ok_bind h
  obtain ⟨rfl, hr2⟩ := inStreamingMode_false hu1 h2
  obtain ⟨w2, v3, h3, h⟩ := ok_bind h
  dsimp only [Bool.false_eq_true, ite_false] at h3
  cases h3
  dsimp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨tx, v4, h4, h⟩ := ok_bind h
  have hu2 : OEL0 s m v2 := ⟨hu.1, hu.2.1, originRegsEq_of_regs (hr2.trans hr1) hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu2 h4
  cases h
  exact memop_post_of_fields ha2 ha3 (by rw [ha1]; rfl)
    (by show (ad.acctype == .AccessType_IFETCH) = false; rw [ha1]; rfl)
    htx ha5 ha6 ha7 ha8 ha9 rfl rfl


theorem CreateAccDescDC (cache : CacheRecord) :
    OrigPost (ArmFull.Functions.CreateAccDescDC cache : M AccessDescriptor)
      (fun a => accDcB' a = true) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescDC at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, _⟩ := newAccDesc_post .AccessType_DC hu h1
  -- NewAccDesc initializes read := false, write := false
  have hrw : ad.read = false ∧ ad.write = false := by
    unfold NewAccDesc at h1
    obtain ⟨_, v0, _, h1⟩ := ok_bind h1
    obtain ⟨_, v2, _, h1⟩ := ok_bind h1
    obtain ⟨_, v3, _, h1⟩ := ok_bind h1
    obtain ⟨_, v4, _, h1⟩ := ok_bind h1
    obtain ⟨_, v5, _, h1⟩ := ok_bind h1
    cases h1; exact ⟨rfl, rfl⟩
  cases h
  simp [accDcB', ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, hrw.1, hrw.2]; decide

theorem CreateAccDescIC (cache : CacheRecord) :
    OrigPost (ArmFull.Functions.CreateAccDescIC cache : M AccessDescriptor)
      (fun a => accDcB' a = true) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescIC at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, _⟩ := newAccDesc_post .AccessType_IC hu h1
  have hrw : ad.read = false ∧ ad.write = false := by
    unfold NewAccDesc at h1
    obtain ⟨_, v0, _, h1⟩ := ok_bind h1
    obtain ⟨_, v2, _, h1⟩ := ok_bind h1
    obtain ⟨_, v3, _, h1⟩ := ok_bind h1
    obtain ⟨_, v4, _, h1⟩ := ok_bind h1
    obtain ⟨_, v5, _, h1⟩ := ok_bind h1
    cases h1; exact ⟨rfl, rfl⟩
  cases h
  simp [accDcB', ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, hrw.1, hrw.2]; decide

theorem CreateAccDescSVENF (contiguous tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescSVENF contiguous tagchecked : M AccessDescriptor)
      (fun a => accReadOrFetchNFB a = true) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescSVENF at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, _, _, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_SVE hu h1
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  obtain ⟨sm, v2, h2, h⟩ := ok_bind h
  obtain ⟨rfl, hr2⟩ := inStreamingMode_false hu1 h2
  obtain ⟨w2, v3, h3, h⟩ := ok_bind h
  dsimp only [Bool.false_eq_true, ite_false] at h3; cases h3
  dsimp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨tx, v4, h4, h⟩ := ok_bind h
  have hu2 : OEL0 s m v2 := ⟨hu.1, hu.2.1, originRegsEq_of_regs (hr2.trans hr1) hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu2 h4
  cases h
  simp [accReadOrFetchNFB, accInScopeNFB', translateKindB, ha1, ha2, ha3, htx, ha7, ha8, ha9]; rfl

theorem CreateAccDescSVEFF (contiguous tagchecked : Bool) :
    OrigPost (ArmFull.Functions.CreateAccDescSVEFF contiguous tagchecked : M AccessDescriptor)
      (fun a => accReadOrFetchNFB a = true) := by
  intro s m st hu a t h
  unfold ArmFull.Functions.CreateAccDescSVEFF at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, _, _, ha7, ha8, ha9, hr1⟩ := newAccDesc_post .AccessType_SVE hu h1
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  obtain ⟨sm, v2, h2, h⟩ := ok_bind h
  obtain ⟨rfl, hr2⟩ := inStreamingMode_false hu1 h2
  obtain ⟨w2, v3, h3, h⟩ := ok_bind h
  dsimp only [Bool.false_eq_true, ite_false] at h3; cases h3
  dsimp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨tx, v4, h4, h⟩ := ok_bind h
  have hu2 : OEL0 s m v2 := ⟨hu.1, hu.2.1, originRegsEq_of_regs (hr2.trans hr1) hu.2.2.1, hu.2.2.2⟩
  have htx := tme_branch_false hu2 h4
  cases h
  simp [accReadOrFetchNFB, accInScopeNFB', translateKindB, ha1, ha2, ha3, htx, ha7, ha8, ha9]; rfl

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Builders
