module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapTranslate
public import IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.ChainWalk.Defs
import all IsaWitness.Chip.GB10.S3StoreOkSat

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000

private theorem mappedWB : WBMap (st false) := by
  intro va c hc ac hf _ alt ha pa a ng gp ho
  have layout : ChainLayout c (memOf (st false)) tbM tbM 0x20000 := by
    rcases cfg_half (u := false) va with h | h <;> rw [h] at hc
    · have := chainOk_lo; rw [hc] at this; exact layout_of_ok c this
    · have := chainOk_hi; rw [hc] at this; exact layout_of_ok c this
  obtain ⟨r, level, addr, d, t, _, hw, rfl⟩ := ok_alt_src ha ho
  obtain ⟨rfl, rfl, rfl⟩ := (walk_good layout va).2 level addr d t (by rw [hw])
  simp only [okAltOf, Outcome.ok.injEq] at ho
  obtain ⟨_, rfl, _⟩ := ho
  have cache : c.dcache = true ∧ c.mair = 0x000000040044ffff#64 ∧ c.ee = false := by
    have htest : ∀ v ∈ [0#64, 0xFFFF000000000000#64],
        (cfgAt (st false) v).any (fun k => k.dcache && k.mair == 0x000000040044ffff#64 && !k.ee) = true := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> decide +kernel
    rcases cfg_half (u := false) va with h | h <;> rw [h] at hc
    · have H := htest 0#64 (by simp)
      simpa only [hc, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] using H
    · have H := htest 0xFFFF000000000000#64 (by simp)
      simpa only [hc, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] using H
  rw [memOf_st, cache.2.2]
  simp only [Cfg.attrs, hf, cache.1, cache.2.1, Bool.false_eq_true, ↓reduceIte]
  decide +kernel

/-- A WB map with a successful eight-byte GPR store translation to the mapped page. -/
public theorem wbMap_store_sat :
    ∃ (s t : State) (acc : AccessDescriptor) (ad : AddressDescriptor),
      WBMap s ∧ acc.el = EL0 ∧ acc.write = true ∧ acc.acctype = .AccessType_GPR ∧
      AArch64_TranslateAddress 0#64 acc true 8 s = .ok ad t ∧ IsFault ad = false ∧
      ad.paddress.address.toNat = 0x20000 ∧ NormalWB ad.memattrs := by
  obtain ⟨ad, t, hr, alt, ha, _, hag, _⟩ :=
    Translate.Proof.translateAddress_with_classV2 scope.toV2 scope.toV2.kind true 8
  obtain ⟨a, g, p, ho⟩ := okAlt ha
  rw [ho] at hag
  have status : ad.fault.statuscode = .Fault_None := hag.2.1
  have hf : IsFault ad = false := by unfold IsFault; rw [status]; rfl
  exact ⟨_, _, _, _, mappedWB, d_el0, rfl, rfl, hr, hf, hag.2.2.1,
    mappedWB.normalWB scope.toV2 (.inl rfl) (.inr rfl) hr hf⟩

end IsaWitness.Chip.GB10
