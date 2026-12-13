/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Translate.Internal.Assemble
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsUpd

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem unpredictableBoolFrame (which : Unpredictable) :
    FrameOk (ConstrainUnpredictableBool which) := by
  unfold ConstrainUnpredictableBool
  frame2_tac

theorem afAllowed_ok (f : FaultRecord) (s0 : State) :
    RegsRuns (AArch64_SettingAccessFlagPermitted f) s0 (afAllowed f) := by
  intro s _
  unfold AArch64_SettingAccessFlagPermitted
  unfold afAllowed
  split
  · exact ⟨true, s, rfl, Frame.refl s, rfl⟩
  · split
    · obtain ⟨b, t, run, frame⟩ := unpredictableBoolFrame .Unpredictable_AFUPDATE s
      exact ⟨b, t, run, frame, trivial⟩
    · exact ⟨false, s, rfl, Frame.refl s, rfl⟩

theorem dbAllowed_ok (f : FaultRecord) (s0 : State) :
    RegsRuns (AArch64_SettingDirtyStatePermitted f) s0 (dbAllowed f) := by
  intro s _
  unfold AArch64_SettingDirtyStatePermitted
  unfold dbAllowed
  split
  · exact ⟨true, s, rfl, Frame.refl s, rfl⟩
  · split
    · obtain ⟨b, t, run, frame⟩ := unpredictableBoolFrame .Unpredictable_DBUPDATE s
      exact ⟨b, t, run, frame, trivial⟩
    · exact ⟨false, s, rfl, Frame.refl s, rfl⟩

theorem access128 (d : BitVec 128) (i : Nat) (hi : i < 128) :
    BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access d i]) = BitVec.ofBool (d.getLsbD i) :=
        by
  simp only [Sail.BitVec.access, Sail.BitVec.join1, getElem!_pos d i hi,
    ← BitVec.getLsbD_eq_getElem (x := d) (i := i) hi, join1_ofBool]
  cases d.getLsbD i <;> rfl

theorem afDefault (f : FaultRecord) : afAllowed f (f.statuscode == Fault.Fault_None) := by
  unfold afAllowed
  cases (f.statuscode == Fault.Fault_None) <;> simp

theorem iteBind {α β : Type} (cond : Prop) [Decidable cond]
    (x y : SailM α) (f : α → SailM β) :
    (if cond then x >>= f else y >>= f) = (if cond then x else y) >>= f := by
  by_cases h : cond <;> simp [h]

theorem descriptorFlags_ok {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) {acc : AccessDescriptor} (scope : InScope s va acc c)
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
    rcases scope.kind with hc | hc | hc <;> rw [hc] <;> rfl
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

theorem updateBitOne (d : BitVec 128) (k : Nat) :
    Sail.BitVec.update d k (Bit 1#1) = d ||| (1#128 <<< k) := by
  change (~~~(1#128 <<< k) &&& d) ||| (1#128 <<< k) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
  cases d.getLsbD i <;> cases (1#128 <<< k).getLsbD i <;> rfl

theorem updateBitZero (d : BitVec 128) (k : Nat) :
    Sail.BitVec.update d k (Bit 0#1) = d &&& ~~~(1#128 <<< k) := by
  change (~~~(1#128 <<< k) &&& d) ||| (0#128 <<< k) = _
  simp [BitVec.and_comm]

theorem descriptorFlags_low (d : BitVec 128) (af db : Bool) :
    (applyDescriptorFlags d af db).setWidth 64 = updVal (d.setWidth 64) af db := by
  cases af <;> cases db <;>
    simp [applyDescriptorFlags, updVal, updateBitOne, updateBitZero]

theorem descriptorFlags_high (d : BitVec 128) (af db : Bool) (k : Nat)
    (hlo : 64 ≤ k) (hhi : k < 128) :
    (applyDescriptorFlags d af db).getLsbD k = d.getLsbD k := by
  have mask7 : (1#128 <<< 7).getLsbD k = false := by
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, show k - 7 ≠ 0 by omega,
      decide_false, Bool.and_false]
  have mask10 : (1#128 <<< 10).getLsbD k = false := by
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, show k - 10 ≠ 0 by omega,
      decide_false, Bool.and_false]
  cases af <;> cases db <;>
    simp only [applyDescriptorFlags, Bool.false_eq_true, ↓reduceIte, updateBitOne, updateBitZero,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hhi, decide_true, mask7, mask10,
      Bool.true_and, Bool.not_false, Bool.or_false, Bool.and_true]

/-- The model skips the CAS exactly when the spec has no leaf update. -/
theorem descriptorFlags_update (a : Nat) (d : BitVec 128) (af db : Bool) :
    let out := applyDescriptorFlags d af db
    leafUpdate a (d.setWidth 64) af db =
      (if out = d then none else some ⟨a, d.setWidth 64, out.setWidth 64⟩) := by
  dsimp only
  have same : applyDescriptorFlags d af db = d ↔
      updVal (d.setWidth 64) af db = d.setWidth 64 := by
    constructor
    · intro h
      rw [← descriptorFlags_low, h]
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      by_cases small : k < 64
      · have hbit := congrArg (fun x => BitVec.getLsbD x k) h
        rw [← descriptorFlags_low] at hbit
        simpa [BitVec.getLsbD_setWidth, small] using hbit
      · exact descriptorFlags_high d af db k (by omega) hk
  by_cases h : applyDescriptorFlags d af db = d
  · simp [leafUpdate_eq, h, same.mp h]
  · have nz : updVal (d.setWidth 64) af db ≠ d.setWidth 64 := fun e => h (same.mpr e)
    simp [leafUpdate_eq, h, nz, descriptorFlags_low]

/-- An AF write to an already-set bit contributes no descriptor change. -/
theorem leafUpdate_maskAF (a : Nat) (d : BitVec 64) (af db : Bool) :
    leafUpdate a d af db = leafUpdate a d (af && !d.getLsbD 10) db := by
  rw [leafUpdate_eq, leafUpdate_eq]
  have same : updVal d af db = updVal d (af && !d.getLsbD 10) db := by
    apply BitVec.eq_of_getLsbD_eq
    intro k _
    rw [updVal_getLsbD, updVal_getLsbD]
    by_cases atAF : k = 10
    · subst k
      cases af <;> cases d.getLsbD 10 <;> simp
    · simp [atAF]
  rw [same]

-- CORE: expose the exact update alternatives used by Spec.translate, including
-- the idempotent write of an AF bit that was already set.
theorem descriptorFlags_alts {c : Cfg} {acc : AccessDescriptor} {f : FaultRecord}
    {d : BitVec 64} {flags : Bool × Bool} (h : descriptorFlagsRel c acc f d flags) (addr : Nat) :
    let afWould := c.ha && !d.getLsbD 10
    let dbWould := c.dbmWritable d.toNat && acc.write
    let result := leafUpdate addr d flags.1 flags.2
    (f.statuscode = Fault.Fault_None → result = leafUpdate addr d c.ha dbWould) ∧
    (f.statuscode = Fault.Fault_Alignment →
      ∃ af db, (af = true → afWould = true) ∧ (db = true → dbWould = true) ∧
        result = leafUpdate addr d af db) ∧
    (f.statuscode = Fault.Fault_Permission →
      ∃ af, (af = true → afWould = true) ∧ result = leafUpdate addr d af false) := by
  obtain ⟨af, db, hadmit, hdb, haf, hd⟩ := h
  let marked := flags.1 && !d.getLsbD 10
  have markWitness (h : marked = true) : (c.ha && !d.getLsbD 10) = true := by
    simp only [marked, haf, Bool.and_eq_true, and_assoc] at h ⊢
    exact ⟨h.1, h.2.2⟩
  have dirtyWitness (h : flags.2 = true) : (c.dbmWritable d.toNat && acc.write) = true := by
    rw [hd] at h
    simp only [Bool.and_eq_true] at h ⊢
    exact h.1
  refine ⟨?_, ?_, ?_⟩
  · intro none
    have a1 : af = true := by simpa [afAllowed, none, show (Fault.Fault_None == Fault.Fault_None) =
                                true from rfl] using hadmit
    have d1 : db = true := by simpa [dbAllowed, none, show (Fault.Fault_None == Fault.Fault_None) =
                                true from rfl] using hdb
    simp [haf, hd, a1, d1]
  · intro _
    exact ⟨marked, flags.2, markWitness, dirtyWitness, leafUpdate_maskAF addr d _ _⟩
  · intro denied
    have dz : db = false := by
      simpa [dbAllowed, denied,
        show (Fault.Fault_Permission == Fault.Fault_None) = false from rfl,
        show (Fault.Fault_Permission == Fault.Fault_Alignment) = false from rfl] using hdb
    refine ⟨marked, markWitness, ?_⟩
    have update := leafUpdate_maskAF addr d flags.1 flags.2
    simpa only [hd, dz, Bool.and_false] using update

end IsaWitness.Std.Translate.Proof
