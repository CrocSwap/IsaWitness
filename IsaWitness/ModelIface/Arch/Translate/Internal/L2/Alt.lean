/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Loop

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
/-- A stage-1 result `r` (fault record, output descriptor) realises the spec outcome `o`. -/
def S1Out (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (f : FaultRecord) (o :
    Outcome)
    (r : FaultRecord × AddressDescriptor) : Prop :=
  match o with
  | .ok pa a nG gp => r.1.statuscode = Fault.Fault_None ∧ Agrees s va acc c (.ok pa a nG gp) r.2
  | .fault k l => r.1.statuscode = k.code ∧ r.1.level = (l : Int) ∧ r.1.access = f.access ∧
    r.1.secondstage = false ∧ r.1.gpcf.gpf = f.gpcf.gpf

theorem faultCode_eq (k : FaultKind) : faultCode k = k.code := by cases k <;> rfl

theorem vaOOR_aligned (c : Cfg) (acc : AccessDescriptor) (aligned : Bool) (va : BitVec 64) :
    c.vaOutOfRange (accessOf acc aligned) va = c.vaOutOfRange (accessOf acc true) va := rfl

/-- The spec's alternatives for a data access whose walk reached a leaf: the one the model's fault
record and
descriptor flags select. -/
theorem leaf_alt (c : Cfg) (m : PhysMem) (acc : AccessDescriptor)
    (hk : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH ∨
    acc.acctype = AccessType.AccessType_ASIMD)
    (aligned : Bool) (va : BitVec 64) (f : FaultRecord) (hf : f.statuscode = Fault.Fault_None)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc aligned) va || c.e0pd) = false)
    (lvl a : Nat) (d : BitVec 64) (tp : TablePerms)
    (hw : (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl, a, d, tp))
    (f2 : FaultRecord) (af db : Bool)
    (hfault : let fa : FaultRecord := if alignFault c acc aligned d = true then
        { f with statuscode := Fault.Fault_Alignment, level := (lvl : Int) } else
            { f with level := (lvl : Int) }
      ((fa.statuscode == Fault.Fault_None) = true → permissionResult c (accessOf acc aligned) d tp
          fa f2) ∧
      ((fa.statuscode == Fault.Fault_None) = false → f2 = fa))
    (hflags : descriptorFlagsRel c acc f2 d (af, db)) :
    let R := translate c m (accessOf acc aligned) va
    R.reads = (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).1 ∧ R.leaf = some (lvl, a, d, tp) ∧
    ∃ alt ∈ R.alts, alt.update = leafUpdate a d af db ∧
      match alt.outcome with
      | .ok pa ats nG gp => f2.statuscode = Fault.Fault_None ∧
          pa = c.outputAddr lvl (c.leafBase lvl d.toNat) d.toNat va ∧ ats = c.attrs (accessOf acc
              aligned) d.toNat ∧
          nG = d.getLsbD 11 ∧ gp = d.getLsbD 50
      | .fault k l => f2.statuscode = k.code ∧ f2.level = (l : Int) ∧ f2.access = f.access := by
  intro R
  have alts := descriptorFlags_alts hflags a
  simp only at alts
  obtain ⟨altNone, altAlign, altPerm⟩ := alts
  generalize hW : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = W at hw
  obtain ⟨rs, wr⟩ := W
  simp only at hw
  subst hw
  simp only [R, translate, hpre, hW, Bool.false_eq_true, ite_false]
  refine ⟨by trivial, by trivial, ?_⟩
  have tb10 : d.toNat.testBit 10 = d.getLsbD 10 := by rw [BitVec.testBit_toNat]
  have hwr : (accessOf acc aligned).write = acc.write := rfl
  obtain hgpr | hif : (acc.acctype == AccessType.AccessType_IFETCH) = false ∨
      acc.acctype = AccessType.AccessType_IFETCH := by
    rcases hk with h | h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr h
    · exact .inl (by rw [h]; rfl)
  rotate_left
  · -- instruction fetch: no alignment fault; execute permission, and Device execute is a choice
    have hfetch : (accessOf acc aligned).fetch = true := by simp only [accessOf, hif]; rfl
    simp only [alignFault, hfetch, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
        Bool.true_and]
      at hfault ⊢
    have hp := hfault.1 (by show (f.statuscode == Fault.Fault_None) = true; rw [hf]; rfl)
    simp only [permissionResult, hfetch, ite_true, Bool.true_and] at hp
    obtain ⟨hlv, hac, -, -, hres⟩ := hp
    by_cases hx : (c.el0Perms tp d.toNat).x = true
    · simp only [hx, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_true] at hres ⊢
      by_cases hdev : (c.attrs (accessOf acc aligned) d.toNat).device = true
      · simp only [hdev, ite_true] at hres ⊢
        rcases hres with hres | hres
        · have hs2 : f2.statuscode = Fault.Fault_None := by rw [hres]; exact hf
          refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (altNone hs2).symm, hs2,
              rfl, rfl, ?_, ?_⟩
          · rw [BitVec.testBit_toNat]
          · rw [BitVec.testBit_toNat]
        · obtain ⟨af', haf', heq⟩ := altPerm hres
          refine ⟨⟨.fault .permission lvl, leafUpdate a d af' false⟩, List.mem_append_left _ ?_,
              heq.symm, hres,
            hlv, hac⟩
          simp only [List.mem_flatMap, List.mem_map]
          refine ⟨af', ?_, false, ?_, rfl⟩
          · cases af' <;> simp only [tb10] <;> split <;> simp_all
          · simp
      · simp only [hdev, Bool.false_eq_true, ite_false] at hres ⊢
        have hs2 : f2.statuscode = Fault.Fault_None := by rw [hres]; exact hf
        refine ⟨_, List.mem_singleton_self _, (altNone hs2).symm, hs2, rfl, rfl, ?_, ?_⟩
        · rw [BitVec.testBit_toNat]
        · rw [BitVec.testBit_toNat]
    · have hx' : (c.el0Perms tp d.toNat).x = false := Bool.eq_false_iff.mpr hx
      simp only [hx', Bool.not_false, ite_true, Bool.and_false, Bool.false_eq_true, ite_false]
          at hres ⊢
      obtain ⟨af', haf', heq⟩ := altPerm hres
      refine ⟨⟨.fault .permission lvl, leafUpdate a d af' false⟩, ?_, heq.symm, hres, hlv, hac⟩
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨af', ?_, false, ?_, rfl⟩
      · cases af' <;> simp only [tb10] <;> split <;> simp_all
      · simp
  have hfetch : (accessOf acc aligned).fetch = false := hgpr
  simp only [alignFault, hfetch, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
      ite_false]
    at hfault ⊢
  by_cases hal : ((c.attrs (accessOf acc aligned) d.toNat).device && !(accessOf acc
      aligned).aligned) = true
  · simp only [hal, ite_true] at hfault ⊢
    have hf2 := hfault.2 rfl
    have hs2 : f2.statuscode = Fault.Fault_Alignment := by rw [hf2]
    obtain ⟨af', db', haf', hdb', heq⟩ := altAlign hs2
    refine ⟨⟨.fault .alignment lvl, leafUpdate a d af' db'⟩, ?_, heq.symm, ?_, ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      refine ⟨af', ?_, db', ?_, rfl⟩
      · cases af' <;> simp only [tb10] <;> split <;> simp_all
      · cases db' <;> split <;> simp_all [hwr]
    · exact hs2
    · rw [hf2]
    · rw [hf2]
  · simp only [hal, Bool.false_eq_true, ite_false] at hfault ⊢
    have hp := hfault.1 (by show (f.statuscode == Fault.Fault_None) = true; rw [hf]; rfl)
    simp only [permissionResult, hfetch, hal, Bool.false_eq_true, ite_false, Bool.false_and] at hp
    obtain ⟨hlv, hac, -, -, hres⟩ := hp
    by_cases hden : ((accessOf acc aligned).read && !(c.el0Perms tp d.toNat).r ||
        (accessOf acc aligned).write && !(c.el0Perms tp d.toNat).w) = true
    · simp only [hden, ite_true] at hres ⊢
      obtain ⟨af', haf', heq⟩ := altPerm hres
      refine ⟨⟨.fault .permission lvl, leafUpdate a d af' false⟩, ?_, heq.symm, hres, hlv, hac⟩
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨af', ?_, false, ?_, rfl⟩
      · cases af' <;> simp only [tb10] <;> split <;> simp_all
      · simp
    · simp only [hden, Bool.false_eq_true, ite_false] at hres ⊢
      have hs2 : f2.statuscode = Fault.Fault_None := by rw [hres]; exact hf
      refine ⟨_, List.mem_singleton_self _, (altNone hs2).symm, hs2, rfl, rfl, ?_, ?_⟩
      · rw [BitVec.testBit_toNat]
      · rw [BitVec.testBit_toNat]

end IsaWitness.Std.Translate.Proof
