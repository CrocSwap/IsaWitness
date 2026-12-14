module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsFault
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

private theorem dc_level_le {c : Cfg} {m : PhysMem} {va : BitVec 64}
    {lvl a : Nat} {d : BitVec 64} {tp : TablePerms}
    (hw : (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl, a, d, tp)) :
    lvl ≤ 3 := by
  have hb := walkFrom_level_bound c m va 4 c.startLevel c.tableBase0 {} (startLevel_le c)
  rw [hw] at hb
  exact hb

/-- Maintenance has no data transfer. A nonempty descriptor update can only set AF,
which is also the update for the aligned access with both read and write clear. -/
private theorem dc_maintenance_update {c : Cfg} {m : PhysMem} {acc : AccessDescriptor}
    {va : BitVec 64} {lvl a : Nat} {d : BitVec 64} {tp : TablePerms}
    {f2 : FaultRecord} {af db : Bool}
    (hr : acc.read = false) (hwrt : acc.write = false)
    (hnf : (accessOf acc true).fetch = false)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false)
    (hw : (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl, a, d, tp))
    (hflags : descriptorFlagsRel c acc f2 d (af, db)) :
    ∀ lu, leafUpdate a d af db = some lu →
      ∃ ac alt, alt ∈ (translate c m ac va).alts ∧ alt.update = some lu := by
  intro lu hup
  obtain ⟨b, _, _, _, ha, hd⟩ := hflags
  change db = _ at hd
  rw [hwrt, Bool.and_false, Bool.false_and] at hd
  subst db
  cases af with
  | false => rw [leafUpdate_ff] at hup; contradiction
  | true =>
    have hha : c.ha = true := by
      change true = (c.ha && b) at ha
      cases h : c.ha <;> simp [h] at ha ⊢
    have hread : (accessOf acc true).read = false := hr
    have hwrite : (accessOf acc true).write = false := hwrt
    have halign : (accessOf acc true).aligned = true := rfl
    refine ⟨accessOf acc true, ?_⟩
    generalize hW : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = W at hw
    obtain ⟨rs, wr⟩ := W
    simp only at hw
    subst wr
    simp only [translate, hpre, hW, Bool.false_eq_true, ite_false, hnf, hread, hwrite,
      halign, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, hha]
    exact ⟨_, List.mem_singleton_self _, hup⟩

/-- A cache leaf preserves the actual fault or address and accounts for every
descriptor change, including optional changes at a fault. -/
public theorem dc_leaf_alt : StDcAlt := by
  intro c m acc hk va f hf hpre lvl a d tp hw f2 af db hfault hflags
  have hle := dc_level_le hw
  have hnf : (accessOf acc true).fetch = false := by
    rcases hk.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [accessOf, h] <;> rfl
  by_cases hz : acc.acctype = .AccessType_DCZero
  · -- A GPR access has the same translation inputs. Device ZVA faults as
    -- the unaligned specification access, so only that case changes alignment.
    let g : AccessDescriptor := { acc with acctype := .AccessType_GPR }
    have heq (b : Bool) : accessOf g b = accessOf acc b := by
      simp only [g, accessOf, hz]
      rfl
    have hflagsG : descriptorFlagsRel c g f2 d (af, db) := hflags
    by_cases dev : (c.attrs (accessOf acc true) d.toNat).device = true
    · have ha : alignFault c g false d = true := by
        have hd : (c.attrs (accessOf g false) d.toNat).device = true := by
          rw [heq]; exact dev
        simp only [alignFault, hd]
        rfl
      have hdc : dcAlignFault c acc d = true := by rw [dcAlignFault, hz, dev]; rfl
      simp only [hdc, ite_true] at hfault
      have hstatus : f2.statuscode = .Fault_Alignment := by rw [hfault.2 rfl]
      have hpg : (c.epd || c.vaOutOfRange (accessOf g false) va || c.e0pd) = false := by
        rw [heq]; exact hpre
      obtain ⟨_, _, alt, hm, hu, _⟩ := leaf_alt c m g (.inl rfl) false va f hf hpg lvl a d tp hw f2
          af db
        (by
          simp only [ha, ite_true]
          exact ⟨fun h => by contradiction, hfault.2⟩) hflagsG
      refine ⟨.fault .alignment lvl, ⟨?_, ?_, ?_⟩, hstatus, ?_, ?_⟩
      · exact fun lu h => ⟨_, alt, hm, hu.trans h⟩
      · intro _ _ _ _ _ h; cases h
      · intro k l h; cases h; exact hle
      · rw [hfault.2 rfl]
      · rw [hfault.2 rfl]
    · have ha : alignFault c g true d = false := by simp [alignFault, accessOf]
      have hdc : dcAlignFault c acc d = false := by simp [dcAlignFault, hz, dev]
      simp only [hdc, Bool.false_eq_true, ite_false] at hfault
      obtain ⟨_, _, alt, hm, hu, hout⟩ := leaf_alt c m g (.inl rfl) true va f hf
        (by rw [heq]; exact hpre) lvl a d tp hw f2 af db
        (by
          simp only [ha, Bool.false_eq_true, ite_false, heq]
          exact ⟨fun h => (hfault.1 h).2.2.2.2.2 hz, hfault.2⟩) hflagsG
      rw [heq] at hm hout
      refine ⟨alt.outcome, ⟨fun lu h => ⟨_, alt, hm, hu.trans h⟩, ?_, ?_⟩, hout⟩
      · exact fun _ _ _ _ _ _ => ⟨alt, hm, rfl⟩
      · exact fun k l h => translate_fault_level_bound c m _ va alt k l hm h
  · have hwrt : acc.write = false := by
      rcases hk.2 with h | h | h
      · exact h.2
      · exact h.2
      · exact (hz h.1).elim
    have hu := dc_maintenance_update hk.1 hwrt hnf hpre hw hflags
    have hdc : dcAlignFault c acc d = false := by
      rcases hk.2 with h | h | h
      · rw [dcAlignFault, h.1]; rfl
      · rw [dcAlignFault, h.1]; rfl
      · exact (hz h.1).elim
    simp only [hdc, Bool.false_eq_true, ite_false] at hfault
    obtain ⟨hl, hac, _, _, hres, _⟩ := hfault.1 (by
      show (f.statuscode == Fault.Fault_None) = true
      rw [hf]; rfl)
    rcases hres with h | h
    · refine ⟨.ok (c.outputAddr lvl (c.leafBase lvl d.toNat) d.toNat va)
        (c.attrs (accessOf acc true) d.toNat) (d.getLsbD 11) (d.getLsbD 50),
        ⟨hu, fun he => (hz he).elim, ?_⟩, ?_, rfl, rfl, rfl, rfl⟩
      · intro k l he; cases he
      · rw [h]; exact hf
    · refine ⟨.fault .permission lvl, ⟨hu, fun he => (hz he).elim, ?_⟩, h, hl, hac⟩
      intro k l he; cases he; exact hle

end IsaWitness.Std.Translate.Proof
