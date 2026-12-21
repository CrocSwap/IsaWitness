/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsWalk
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.TwoRun.MemReadProofP
import IsaWitness.Release.Export.FormsStepLoadStorePair
import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedPairDefs
import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.ModelIface.Step.Export.UserMappedLoad

/-! Concrete aligned single and paired read domains for guarded access descriptors. -/

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
set_option autoImplicit false

section Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
open IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start config loadAcc loadScope load_leaf
  start_mem start_get lookup)

/-- Concrete EL2&0 witness: `start.regs` satisfies `AccRegsOk`
(`security0 = SS_NonSecure ∧ tmeFlag = false`). -/
theorem accRegsOk_start : AccRegsOk start.regs := by
  refine ⟨?_, ?_⟩
  · unfold Mem.security0
    have h1 : featureAt start.regs .FEAT_RME = false := by decide +kernel
    have h2 : Regime.haveEL start.regs EL3 = true := by unfold Regime.haveEL; decide +kernel
    have h3 : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get start.regs) = 1#1 := by decide +kernel
    simp only [h1, h2, h3]; rfl
  · unfold Mem.tmeFlag; decide +kernel

private theorem accGPR0_accessOf_eq_loadAcc (tag : Bool) (D : AccessDescriptor) (r : Regs) :
    accessOf (Mem.accGPR0 .MemOp_LOAD false false tag D r) true = accessOf loadAcc true := by
  simp [accessOf, Mem.accGPR0, Mem.accGPR, loadAcc,
    IsaWitness.ModelIface.Step.Leak.L3A.Mapped.storeAcc]
  decide

private theorem inScope_start_accGPR0 (tag : Bool) (D : AccessDescriptor) (r : Regs)
    (hrOk : AccRegsOk r) :
    InScope start 0#64 (Mem.accGPR0 .MemOp_LOAD false false tag D r) config where
  cfg := loadScope.cfg
  el0 := rfl
  nonsecure := hrOk.1
  kind := .inl rfl
  plain := ⟨hrOk.2, rfl, rfl, rfl, rfl, rfl⟩
  s1on := loadScope.s1on
  execEL0 := loadScope.execEL0
  aarch64 := loadScope.aarch64
  aa64el0 := loadScope.aa64el0
  noA32 := loadScope.noA32
  curSS := by
    have hss : (Mem.accGPR0 .MemOp_LOAD false false tag D r).ss = loadAcc.ss := hrOk.1
    rw [hss]; exact loadScope.curSS
  noSPE := loadScope.noSPE
  debugQuiet := loadScope.debugQuiet
  descMem := by
    intro a ha
    rw [accGPR0_accessOf_eq_loadAcc] at ha
    exact loadScope.descMem a ha

private theorem start_pa_ram_backed (n : Nat) (hn : n ≤ 8) :
    (∀ i < n, isMMIO (0x20000 + i) = false) ∧ 0x20000 + n ≤ 2 ^ 56 ∧
    (∀ i < n, (start.mem.get? (0x20000 + i)).isSome = true) := by
  have h16 : ∀ i < 8, isMMIO (0x20000 + i) = false ∧ (lookup (0x20000 + i)).isSome = true := by
    intro i hi
    have hmem : i ∈ List.range 8 := List.mem_range.mpr hi
    have hall : (List.range 8).all (fun k =>
        !isMMIO (0x20000 + k) && (lookup (0x20000 + k)).isSome) = true := by decide +kernel
    have hk := List.all_eq_true.mp hall i hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact hk
  refine ⟨fun i hi => (h16 i (Nat.lt_of_lt_of_le hi hn)).1, by omega, fun i hi => ?_⟩
  rw [start_get]
  exact (h16 i (Nat.lt_of_lt_of_le hi hn)).2

/-- D2049 concrete non-vacuity witness: `AlignedInScopeAtP 0#64 8 false start` holds
(whereas the deprecated unconstrained-`r` `AlignedInScopeAt` is false at every state). -/
theorem alignedInScopeAtP_nonvacuous : AlignedInScopeAtP 0#64 8 false start := by
  refine ⟨by decide, fun D r hrOk => ?_⟩
  refine ⟨config, inScope_start_accGPR0 false D r hrOk, fun alt halt pa a g p hok => ?_⟩
  rw [accGPR0_accessOf_eq_loadAcc] at halt
  obtain ⟨⟨a', g', p', hpa⟩, hupd⟩ := load_leaf halt
  rw [hpa] at hok; cases hok; rw [hupd]
  simpa [applyUpdate] using start_pa_ram_backed 8 (by omega)

/-- D2049 concrete non-vacuity witness: `PairAlignedInScopeAtP 0#64 8 false start` holds
(whereas the deprecated unconstrained-`r` `PairAlignedInScopeAt` is false at every state). -/
theorem pairAlignedInScopeAtP_nonvacuous : PairAlignedInScopeAtP 0#64 8 false start := by
  refine ⟨by decide, fun D r hrOk => ⟨fun _ => ?_, fun hnot => ?_⟩⟩
  · refine ⟨config, inScope_start_accGPR0 false D r hrOk, fun alt halt pa a g p hok => ?_⟩
    rw [accGPR0_accessOf_eq_loadAcc] at halt
    obtain ⟨⟨a', g', p', hpa⟩, hupd⟩ := load_leaf halt
    rw [hpa] at hok; cases hok; rw [hupd]
    simpa [applyUpdate] using start_pa_ram_backed 8 (by omega)
  · exfalso
    exact hnot (IsaWitness.Std.Mem.Store.inQuantity16_of_aligned
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (by unfold IsaWitness.Std.Mem.Store.isAligned; decide))


private theorem foldl_insert8_get?_of_not_mem (m : Std.ExtHashMap Nat (BitVec 8))
    (xs : List Nat) (a : Nat) (h : ∀ i ∈ xs, 0x20008 + i ≠ a) :
    (xs.foldl (fun m i => m.insert (0x20008 + i) 0#8) m).get? a = m.get? a := by
  induction xs generalizing m with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun i hi => h i (List.Mem.tail x hi))]
    have hne : 0x20008 + x ≠ a := h x (List.Mem.head rest)
    simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, hne]

private theorem foldl_insert8_get?_of_mem (m : Std.ExtHashMap Nat (BitVec 8))
    (xs : List Nat) (k : Nat) (hk : k ∈ xs) :
    ((xs.foldl (fun m i => m.insert (0x20008 + i) 0#8) m).get? (0x20008 + k)).isSome = true := by
  induction xs generalizing m with
  | nil => cases hk
  | cons x rest ih =>
    simp only [List.foldl_cons]
    cases hk with
    | head =>
      by_cases hmem : k ∈ rest
      · exact ih _ hmem
      · rw [foldl_insert8_get?_of_not_mem _ _ _ (fun i hi e => hmem (by
          have : i = k := by omega
          subst this; exact hi))]
        simp [Std.ExtHashMap.get?_eq_getElem?]
    | tail _ htail => exact ih _ htail

private theorem start_none_hi8 : ∀ k < 8, start.mem.get? (0x20008 + k) = none := by
  intro k hk
  rw [start_get]
  have hall : (List.range 8).all (fun j => (lookup (0x20008 + j)).isNone) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  exact Option.isNone_iff_eq_none.mp h

private theorem start16_mem_of_some {a : Nat} (h : (start.mem.get? a).isSome = true) :
    start16.mem.get? a = start.mem.get? a := by
  unfold start16
  refine foldl_insert8_get?_of_not_mem start.mem (List.range 8) a fun i hi heq => ?_
  have hn := start_none_hi8 i (List.mem_range.mp hi)
  rw [heq] at hn; rw [hn] at h; cases h

private theorem start16_pa_backed16 :
    (∀ i < 16, isMMIO (0x20000 + i) = false) ∧ 0x20000 + 16 ≤ 2 ^ 56 ∧
    (∀ i < 16, (start16.mem.get? (0x20000 + i)).isSome = true) := by
  have hmmio : ∀ k < 16, isMMIO (0x20000 + k) = false := by
    intro k hk
    have hall : (List.range 16).all (fun j => !isMMIO (0x20000 + j)) = true := by decide +kernel
    have h := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    simpa using h
  refine ⟨hmmio, by omega, fun i hi => ?_⟩
  by_cases hlt : i < 8
  · have h8 := (start_pa_ram_backed 8 (by omega)).2.2 i hlt
    rw [start16_mem_of_some h8]; exact h8
  · have hk : i - 8 < 8 := by omega
    have heq : 0x20000 + i = 0x20008 + (i - 8) := by omega
    rw [heq]
    exact foldl_insert8_get?_of_mem start.mem (List.range 8) (i - 8) (List.mem_range.mpr hk)

theorem sameWalk : translate config (memOf start16) (accessOf loadAcc true) 0#64 =
      translate config (memOf start) (accessOf loadAcc true) 0#64 := by
    refine IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsWalk.readSetLocal
      config (accessOf loadAcc true) 0#64
      (memOf start) (memOf start16)
      fun a ha i hi => ?_
    have hsome := (loadScope.descMem a ha i hi).1
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      start16_mem_of_some hsome]

theorem readExists : ∃ alt ∈ (translate config (memOf start16) (accessOf loadAcc true) 0#64).alts,
    ∃ a g p, alt.outcome = .ok 0x20000 a g p := by
  rw [sameWalk]
  have hn : (translate config (memOf start) (accessOf loadAcc true) 0#64).alts.isEmpty = false := by
    rw [start_mem]
    decide +kernel
  generalize he : (translate config (memOf start) (accessOf loadAcc true) 0#64).alts = xs at hn ⊢
  cases xs with
  | nil => contradiction
  | cons a xs =>
    refine ⟨a, by simp, (load_leaf ?_).1⟩
    rw [he]
    simp

/-- D2049 concrete non-vacuity witness (16-byte in-quantity `LDP` at `VA 0#64 → PA 0x20000`,
covering X-register pair width `n = 16`). Note: `start16` witnesses the `inQuantity16` branch
at `n = 16`; the half-split branch (`¬inQuantity16`) uses the same `AccRegsOk`-guarded `InScope`
on each 8-byte half. -/
private theorem paired16 (tag : Bool) : PairAlignedInScopeAtP 0#64 16 tag start16 := by
  have htr := sameWalk
  refine ⟨by decide, fun D r hrOk => ⟨fun _ => ?_, fun hnot => ?_⟩⟩
  · refine ⟨config, ?_, fun alt halt pa a g p hok => ?_⟩
    · letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
      exact IsaWitness.Std.Mem.Store.inScope_transport
        (inScope_start_accGPR0 tag D r hrOk) rfl
        (by rw [accGPR0_accessOf_eq_loadAcc, htr])
        (fun x hx => by rw [start16_mem_of_some hx]; exact hx)
    · rw [accGPR0_accessOf_eq_loadAcc, htr] at halt
      obtain ⟨⟨_, _, _, hpa⟩, hupd⟩ := load_leaf halt
      rw [hpa] at hok; cases hok; rw [hupd]
      simpa [applyUpdate] using start16_pa_backed16
  · exfalso
    exact hnot (IsaWitness.Std.Mem.Store.inQuantity16_of_aligned
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (by unfold IsaWitness.Std.Mem.Store.isAligned; decide))

theorem pairAlignedInScopeAtP_nonvacuous16 : PairAlignedInScopeAtP 0#64 16 false start16 :=
  paired16 false

theorem pairedTagged : PairAlignedInScopeAtP 0#64 16 true start16 := paired16 true

end Witness

end IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
