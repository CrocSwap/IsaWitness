/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Kit.Translate.Internal.Equiv

@[expose] public section

/-!
# GB10: the scope of `TranslateEquiv` is inhabited

`TranslateEquiv` (proved in `IsaWitness.Std.Translate.Proof.translateEquiv`) quantifies over states in `InScope`.
This module exhibits one on GB10: the evidence-backed VHE witness `vheWitness` (see chip/EVIDENCE.md), extended
with eight zero bytes at physical address 0, where the level-0 walk of `va = 0` reads its descriptor
(`TTBR0_EL2 = 0` in the witness). The access is a NonSecure EL0 data read. The translation regime is EL2&0 with
hardware Access-flag and dirty-state management on (`HA = HD = 1`), matching the deployed host TCR.

The model's queries on the concrete state are evaluated by the kernel only (`decide +kernel`). Reductions of the
concrete model state on the Meta side exceed the 12 GB cap.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Chip.GB10.TranslateScope

set_option autoImplicit false

abbrev ins (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) : Std.ExtHashMap Nat (BitVec 8) := m.insert a 0#8

private theorem fold_getD (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (hm : ∀ a, m.getD a 0#8 = 0#8)
    (a : Nat) : (l.foldl ins m).getD a 0#8 = 0#8 := by
  induction l generalizing m with
  | nil => exact hm a
  | cons x xs ih =>
    refine ih _ fun b => ?_
    simp only [ins, Std.ExtHashMap.getD_insert]
    split
    · rfl
    · exact hm b

private theorem fold_some (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) (hm : (m[a]?).isSome) :
    ((l.foldl ins m)[a]?).isSome := by
  induction l generalizing m with
  | nil => exact hm
  | cons x xs ih =>
    refine ih _ ?_
    simp only [ins, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact hm

private theorem fold_mem (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) (h : a ∈ l) :
    ((l.foldl ins m)[a]?).isSome := by
  induction l generalizing m with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · refine fold_some xs _ _ ?_
      simp only [ins, Std.ExtHashMap.getElem?_insert, beq_self_eq_true, ite_true]; rfl
    · exact ih _ h

/-- The GB10 VHE witness with the level-0 descriptor of `va = 0` (bytes `0..7`) in memory. -/
noncomputable def scopeState : State :=
  { vheWitness (-1) with mem := (List.range 8).foldl ins (vheWitness (-1)).mem }

/-- A NonSecure EL0 data read. -/
def scopeAcc : AccessDescriptor :=
  { (default : AccessDescriptor) with
    el := 0#2, ss := .SS_NonSecure, acctype := .AccessType_GPR,
    transactional := false, nonfault := false, firstfault := false, ls64 := false,
    tagaccess := false, a32lsmd := false, read := true, write := false }

/-- `Regime` and `SecurityState` have no `DecidableEq`: the kernel decides these Boolean classifiers instead. -/
def isEL20 : Regime → Bool
  | .Regime_EL20 => true
  | _ => false

theorem eq_of_isEL20 {r : Regime} (h : isEL20 r = true) : r = .Regime_EL20 := by
  cases r <;> first | rfl | cases h

def isSomeNS : Option SecurityState → Bool
  | some .SS_NonSecure => true
  | _ => false

theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) : o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

theorem scope_regs : scopeState.regs = (vheWitness (-1)).regs := rfl

/-- Every concrete-state query about `scopeState`, as one Boolean that the kernel evaluates once: within one
declaration the kernel's caches share the model's reductions of the witness state, which separate
`decide +kernel` calls each re-ran (about 3 s apiece). -/
noncomputable def scopeChecks : Bool :=
  (cfgAt scopeState 0#64).any (fun c => isEL20 c.regime &&
      (c.ha &&
      (c.hd &&
      (decide ((translate c (fun _ => 0#8) (accessOf scopeAcc true) 0#64).reads = [0]))))) &&
  (decide (runVal (AArch64_S1Enabled .Regime_EL20 scopeAcc.acctype) scopeState = some true) &&
  (decide (scopeState.regs.PSTATE.EL = 0#2) &&
  (decide (scopeState.regs.PSTATE.nRW = 0#1) &&
  (featureAt scopeState.regs .FEAT_AA64EL0 &&
  (decide (featureAt scopeState.regs .FEAT_AA32EL1 = false) &&
  (decide (featureAt scopeState.regs .FEAT_AA32EL2 = false) &&
  (decide (featureAt scopeState.regs .FEAT_AA32EL3 = false) &&
  (isSomeNS (runVal (CurrentSecurityState ()) scopeState) &&
  (decide (Register.SPESampleInFlight.get scopeState.regs = false) &&
  ((runVal (AArch64_GenerateDebugExceptions ()) scopeState).isSome &&
  (decide (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get scopeState.regs) = 0#1) &&
  (decide (runVal (HaltOnBreakpointOrWatchpoint ()) scopeState = some false)))))))))))))

theorem scopeChecks_ok : scopeChecks = true := by decide +kernel

theorem scope_facts :
    (cfgAt scopeState 0#64).any (fun c => isEL20 c.regime &&
      (c.ha &&
      (c.hd &&
      (decide ((translate c (fun _ => 0#8) (accessOf scopeAcc true) 0#64).reads = [0]))))) = true ∧
    runVal (AArch64_S1Enabled .Regime_EL20 scopeAcc.acctype) scopeState = some true ∧
    scopeState.regs.PSTATE.EL = 0#2 ∧
    scopeState.regs.PSTATE.nRW = 0#1 ∧
    featureAt scopeState.regs .FEAT_AA64EL0 = true ∧
    featureAt scopeState.regs .FEAT_AA32EL1 = false ∧
    featureAt scopeState.regs .FEAT_AA32EL2 = false ∧
    featureAt scopeState.regs .FEAT_AA32EL3 = false ∧
    isSomeNS (runVal (CurrentSecurityState ()) scopeState) = true ∧
    Register.SPESampleInFlight.get scopeState.regs = false ∧
    (runVal (AArch64_GenerateDebugExceptions ()) scopeState).isSome = true ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get scopeState.regs) = 0#1 ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) scopeState = some false := by
  have h := scopeChecks_ok
  simp only [scopeChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem scopeCfg_isSome : (cfgAt scopeState 0#64).isSome = true := by
  have h := scope_facts.1
  cases hc : cfgAt scopeState 0#64 with
  | none => rw [hc] at h; exact absurd h (by decide)
  | some c => rfl

/-- The translation configuration at the witness. -/
noncomputable def scopeCfg : Cfg := (cfgAt scopeState 0#64).get scopeCfg_isSome

theorem scopeCfg_eq : cfgAt scopeState 0#64 = some scopeCfg := (Option.some_get _).symm

/-- The regime is VHE EL2&0 with hardware AF and dirty-state management. -/
private theorem scopeCfg_facts : (isEL20 scopeCfg.regime &&
    (scopeCfg.ha &&
    (scopeCfg.hd &&
    (decide ((translate scopeCfg (fun _ => 0#8) (accessOf scopeAcc true) 0#64).reads = [0]))))) = true := by
  have h := scope_facts.1
  rw [scopeCfg_eq, Option.any_some] at h
  exact h


theorem scopeCfg_regime : scopeCfg.regime = .Regime_EL20 := by
  have h := scopeCfg_facts; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact eq_of_isEL20 h.1
theorem scopeCfg_ha : scopeCfg.ha = true := by
  have h := scopeCfg_facts; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2.1
theorem scopeCfg_hd : scopeCfg.hd = true := by
  have h := scopeCfg_facts; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2.2.1

theorem memOf_scope : memOf scopeState = fun _ => 0#8 := by
  funext a
  show scopeState.mem.getD a 0#8 = 0#8
  refine fold_getD _ _ (fun b => ?_) a
  show (∅ : Std.ExtHashMap Nat (BitVec 8)).getD b 0#8 = 0#8
  exact Std.ExtHashMap.getD_empty

theorem scope_reads : (translate scopeCfg (memOf scopeState) (accessOf scopeAcc true) 0#64).reads = [0] := by
  have h := scopeCfg_facts; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [memOf_scope]; exact h.2.2.2

theorem scope_debug_isSome : (runVal (AArch64_GenerateDebugExceptions ()) scopeState).isSome = true :=
  scope_facts.2.2.2.2.2.2.2.2.2.2.1

/-- `InScope` holds at the GB10 witness. -/
theorem gb10_inScope : InScope scopeState 0#64 scopeAcc scopeCfg where
  cfg := scopeCfg_eq
  el0 := rfl
  nonsecure := rfl
  kind := Or.inl rfl
  plain := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  s1on := by rw [scopeCfg_regime]; exact scope_facts.2.1
  execEL0 := scope_facts.2.2.1
  aarch64 := scope_facts.2.2.2.1
  aa64el0 := scope_facts.2.2.2.2.1
  noA32 := ⟨scope_facts.2.2.2.2.2.1, scope_facts.2.2.2.2.2.2.1, scope_facts.2.2.2.2.2.2.2.1⟩
  curSS := eq_of_isSomeNS scope_facts.2.2.2.2.2.2.2.2.1
  noSPE := scope_facts.2.2.2.2.2.2.2.2.2.1
  debugQuiet := ⟨⟨_, (Option.some_get scope_debug_isSome).symm, Or.inr scope_facts.2.2.2.2.2.2.2.2.2.2.2.1⟩, scope_facts.2.2.2.2.2.2.2.2.2.2.2.2⟩
  descMem := by
    intro a ha i hi
    rw [scope_reads] at ha
    have ha0 : a = 0 := List.mem_singleton.mp ha
    subst a
    refine ⟨?_, ?_⟩
    · show ((scopeState.mem)[0 + i]?).isSome = true
      exact fold_mem _ _ _ (List.mem_range.mpr (by omega))
    · have : (0 + i) >>> 16 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
      rw [this]; exact ⟨by decide, by decide⟩

/-- The witness keeps the evidence-backed VHE host controls (it differs from `vheWitness` only in memory). -/
theorem scopeShape : VheWitnessShape scopeState :=
  have w := vheWitnessShape (-1)
  { hardware := by rw [scope_regs]; exact w.hardware
    hcr := by rw [scope_regs]; exact w.hcr
    tcr := by rw [scope_regs]; exact w.tcr
    sctlr := by rw [scope_regs]; exact w.sctlr
    mair := by rw [scope_regs]; exact w.mair
    scr := by rw [scope_regs]; exact w.scr }

/-- On GB10 the scope of `TranslateEquiv` is inhabited: a state with the evidence-backed VHE host controls, in
the EL2&0 regime with `HA = HD = 1`, satisfies `InScope`. -/
theorem gb10_translate_scope :
    ∃ s va acc c, InScope s va acc c ∧ VheWitnessShape s ∧ c.regime = .Regime_EL20 ∧ c.ha = true ∧
      c.hd = true :=
  ⟨scopeState, 0#64, scopeAcc, scopeCfg, gb10_inScope, scopeShape, scopeCfg_regime, scopeCfg_ha, scopeCfg_hd⟩

/-! ## The success path

A two-level mapping: at PA 0 a level-0 table descriptor (`0x1003`, next table at `0x1000`); at `0x1000` a level-1
block descriptor (`0x40000741`: 1 GiB block at PA `0x40000000`, MAIR index 0 = Normal write-back, inner
shareable, EL0 read/write (AP = 01), access flag set). The walk of `va = 0` reaches the leaf and every architecturally
allowed outcome is a successful translation. -/

abbrev ins2 (m : Std.ExtHashMap Nat (BitVec 8)) (p : Nat × BitVec 8) : Std.ExtHashMap Nat (BitVec 8) :=
  m.insert p.1 p.2

private theorem fold2_get (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) :
    (l.foldl ins2 m)[a]? = match l.reverse.find? (fun p => p.1 == a) with
      | some p => some p.2
      | none => m[a]? := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.find?_append]
    cases xs.reverse.find? (fun p => p.1 == a) with
    | some p => rfl
    | none =>
      simp only [Option.none_or, List.find?_cons, List.find?_nil, ins2, Std.ExtHashMap.getElem?_insert]
      split
      · rename_i h; simp only [h]
      · rename_i h; simp only [Bool.not_eq_true] at h; simp only [h]

/-- Little-endian bytes of a 64-bit word at an address. -/
def wordBytes (addr : Nat) (w : BitVec 64) : List (Nat × BitVec 8) :=
  (List.range 8).map fun i => (addr + i, w.extractLsb' (8 * i) 8)

/-- The page-table bytes of the mapped witness. -/
def mappedBytes : List (Nat × BitVec 8) := wordBytes 0 0x1003#64 ++ wordBytes 0x1000 0x40000741#64

/-- The bytes as a total function, absent bytes reading zero (as `memOf` reads them). -/
def mappedMem (a : Nat) : BitVec 8 :=
  match mappedBytes.reverse.find? (fun p => p.1 == a) with
  | some p => p.2
  | none => 0#8

/-- The GB10 VHE witness with the two page-table descriptors in memory. -/
noncomputable def mappedState : State :=
  { vheWitness (-1) with mem := mappedBytes.foldl ins2 (vheWitness (-1)).mem }

theorem mapped_regs : mappedState.regs = (vheWitness (-1)).regs := rfl

theorem mapped_get (a : Nat) : mappedState.mem[a]? = match mappedBytes.reverse.find? (fun p => p.1 == a) with
    | some p => some p.2
    | none => none := by
  show (mappedBytes.foldl ins2 (vheWitness (-1)).mem)[a]? = _
  rw [fold2_get]
  cases mappedBytes.reverse.find? (fun p => p.1 == a) with
  | some p => rfl
  | none => exact Std.ExtHashMap.getElem?_empty

theorem memOf_mapped : memOf mappedState = mappedMem := by
  funext a
  show mappedState.mem.getD a 0#8 = mappedMem a
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, mapped_get]
  unfold mappedMem
  cases mappedBytes.reverse.find? (fun p => p.1 == a) <;> rfl

/-- Whether an outcome is a successful translation. -/
def outcomeOk : Translate.Outcome → Bool
  | .ok .. => true
  | .fault .. => false

/-- Every concrete-state query about `mappedState`, as one Boolean that the kernel evaluates once: within one
declaration the kernel's caches share the model's reductions of the witness state, which separate
`decide +kernel` calls each re-ran (about 3 s apiece). -/
noncomputable def mappedChecks : Bool :=
  (cfgAt mappedState 0#64).any (fun c => isEL20 c.regime &&
      (c.ha &&
      (c.hd &&
      (decide ((translate c mappedMem (accessOf scopeAcc true) 0#64).reads = [0, 0x1000]) &&
      ((translate c mappedMem (accessOf scopeAcc false) 0#64).leaf.isSome &&
      ((translate c mappedMem (accessOf scopeAcc false) 0#64).alts.all (fun alt => outcomeOk alt.outcome) &&
      ((translate c mappedMem (accessOf scopeAcc true) 0#64).leaf.isSome &&
      ((translate c mappedMem (accessOf scopeAcc true) 0#64).alts.all (fun alt => outcomeOk alt.outcome))))))))) &&
  (decide (runVal (AArch64_S1Enabled .Regime_EL20 scopeAcc.acctype) mappedState = some true) &&
  (decide (mappedState.regs.PSTATE.EL = 0#2) &&
  (decide (mappedState.regs.PSTATE.nRW = 0#1) &&
  (featureAt mappedState.regs .FEAT_AA64EL0 &&
  (decide (featureAt mappedState.regs .FEAT_AA32EL1 = false) &&
  (decide (featureAt mappedState.regs .FEAT_AA32EL2 = false) &&
  (decide (featureAt mappedState.regs .FEAT_AA32EL3 = false) &&
  (isSomeNS (runVal (CurrentSecurityState ()) mappedState) &&
  (decide (Register.SPESampleInFlight.get mappedState.regs = false) &&
  ((runVal (AArch64_GenerateDebugExceptions ()) mappedState).isSome &&
  (decide (_get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get mappedState.regs) = 0#1) &&
  (decide (runVal (HaltOnBreakpointOrWatchpoint ()) mappedState = some false)))))))))))))

theorem mappedChecks_ok : mappedChecks = true := by decide +kernel

theorem mapped_facts :
    (cfgAt mappedState 0#64).any (fun c => isEL20 c.regime &&
      (c.ha &&
      (c.hd &&
      (decide ((translate c mappedMem (accessOf scopeAcc true) 0#64).reads = [0, 0x1000]) &&
      ((translate c mappedMem (accessOf scopeAcc false) 0#64).leaf.isSome &&
      ((translate c mappedMem (accessOf scopeAcc false) 0#64).alts.all (fun alt => outcomeOk alt.outcome) &&
      ((translate c mappedMem (accessOf scopeAcc true) 0#64).leaf.isSome &&
      ((translate c mappedMem (accessOf scopeAcc true) 0#64).alts.all (fun alt => outcomeOk alt.outcome))))))))) = true ∧
    runVal (AArch64_S1Enabled .Regime_EL20 scopeAcc.acctype) mappedState = some true ∧
    mappedState.regs.PSTATE.EL = 0#2 ∧
    mappedState.regs.PSTATE.nRW = 0#1 ∧
    featureAt mappedState.regs .FEAT_AA64EL0 = true ∧
    featureAt mappedState.regs .FEAT_AA32EL1 = false ∧
    featureAt mappedState.regs .FEAT_AA32EL2 = false ∧
    featureAt mappedState.regs .FEAT_AA32EL3 = false ∧
    isSomeNS (runVal (CurrentSecurityState ()) mappedState) = true ∧
    Register.SPESampleInFlight.get mappedState.regs = false ∧
    (runVal (AArch64_GenerateDebugExceptions ()) mappedState).isSome = true ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get mappedState.regs) = 0#1 ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) mappedState = some false := by
  have h := mappedChecks_ok
  simp only [mappedChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem mappedCfg_isSome : (cfgAt mappedState 0#64).isSome = true := by
  have h := mapped_facts.1
  cases hc : cfgAt mappedState 0#64 with
  | none => rw [hc] at h; exact absurd h (by decide)
  | some c => rfl

/-- The translation configuration at the mapped witness. -/
noncomputable def mappedCfg : Cfg := (cfgAt mappedState 0#64).get mappedCfg_isSome

theorem mappedCfg_eq : cfgAt mappedState 0#64 = some mappedCfg := (Option.some_get _).symm

private theorem mappedCfg_facts : (isEL20 mappedCfg.regime &&
    (mappedCfg.ha &&
    (mappedCfg.hd &&
    (decide ((translate mappedCfg mappedMem (accessOf scopeAcc true) 0#64).reads = [0, 0x1000]) &&
    ((translate mappedCfg mappedMem (accessOf scopeAcc false) 0#64).leaf.isSome &&
    ((translate mappedCfg mappedMem (accessOf scopeAcc false) 0#64).alts.all (fun alt => outcomeOk alt.outcome) &&
    ((translate mappedCfg mappedMem (accessOf scopeAcc true) 0#64).leaf.isSome &&
    ((translate mappedCfg mappedMem (accessOf scopeAcc true) 0#64).alts.all (fun alt => outcomeOk alt.outcome))))))))) = true := by
  have h := mapped_facts.1
  rw [mappedCfg_eq, Option.any_some] at h
  exact h


theorem mappedCfg_regime : mappedCfg.regime = .Regime_EL20 := by
  have h := mappedCfg_facts; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact eq_of_isEL20 h.1
theorem mappedCfg_ha : mappedCfg.ha = true := by
  have h := mappedCfg_facts; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2.1
theorem mappedCfg_hd : mappedCfg.hd = true := by
  have h := mappedCfg_facts; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2.2.1

theorem mapped_reads :
    (translate mappedCfg (memOf mappedState) (accessOf scopeAcc true) 0#64).reads = [0, 0x1000] := by
  have h := mappedCfg_facts; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [memOf_mapped]; exact h.2.2.2.1

/-- The walk reaches the level-1 block leaf, and every allowed outcome is a successful translation. -/
theorem mapped_success (aligned : Bool) :
    (translate mappedCfg (memOf mappedState) (accessOf scopeAcc aligned) 0#64).leaf.isSome = true ∧
      (translate mappedCfg (memOf mappedState) (accessOf scopeAcc aligned) 0#64).alts.all
        (fun alt => outcomeOk alt.outcome) = true := by
  have h := mappedCfg_facts; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [memOf_mapped]; cases aligned
  · exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem mapped_debug_isSome : (runVal (AArch64_GenerateDebugExceptions ()) mappedState).isSome = true :=
  mapped_facts.2.2.2.2.2.2.2.2.2.2.1

/-- `InScope` holds at the mapped GB10 witness. -/
theorem gb10_inScope_mapped : InScope mappedState 0#64 scopeAcc mappedCfg where
  cfg := mappedCfg_eq
  el0 := rfl
  nonsecure := rfl
  kind := Or.inl rfl
  plain := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  s1on := by rw [mappedCfg_regime]; exact mapped_facts.2.1
  execEL0 := mapped_facts.2.2.1
  aarch64 := mapped_facts.2.2.2.1
  aa64el0 := mapped_facts.2.2.2.2.1
  noA32 := ⟨mapped_facts.2.2.2.2.2.1, mapped_facts.2.2.2.2.2.2.1, mapped_facts.2.2.2.2.2.2.2.1⟩
  curSS := eq_of_isSomeNS mapped_facts.2.2.2.2.2.2.2.2.1
  noSPE := mapped_facts.2.2.2.2.2.2.2.2.2.1
  debugQuiet := ⟨⟨_, (Option.some_get mapped_debug_isSome).symm, Or.inr mapped_facts.2.2.2.2.2.2.2.2.2.2.2.1⟩, mapped_facts.2.2.2.2.2.2.2.2.2.2.2.2⟩
  descMem := by
    intro a ha i hi
    rw [mapped_reads] at ha
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨?_, ?_⟩
      · show (mappedState.mem[0 + i]?).isSome = true
        rw [mapped_get]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · rcases List.mem_singleton.mp ha with rfl
      refine ⟨?_, ?_⟩
      · show (mappedState.mem[0x1000 + i]?).isSome = true
        rw [mapped_get]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem mappedShape : VheWitnessShape mappedState :=
  have w := vheWitnessShape (-1)
  { hardware := by rw [mapped_regs]; exact w.hardware
    hcr := by rw [mapped_regs]; exact w.hcr
    tcr := by rw [mapped_regs]; exact w.tcr
    sctlr := by rw [mapped_regs]; exact w.sctlr
    mair := by rw [mapped_regs]; exact w.mair
    scr := by rw [mapped_regs]; exact w.scr }

/-- On GB10 the success path of `TranslateEquiv` is inhabited: an in-scope state with the evidence-backed VHE host
controls (EL2&0, `HA = HD = 1`) whose walk reaches a leaf, with every allowed outcome a successful translation. -/
theorem gb10_translate_scope_success :
    ∃ s va acc c, InScope s va acc c ∧ VheWitnessShape s ∧ c.regime = .Regime_EL20 ∧ c.ha = true ∧
      c.hd = true ∧ ∀ aligned, (translate c (memOf s) (accessOf acc aligned) va).leaf.isSome = true ∧
        (translate c (memOf s) (accessOf acc aligned) va).alts.all (fun alt => outcomeOk alt.outcome) = true :=
  ⟨mappedState, 0#64, scopeAcc, mappedCfg, gb10_inScope_mapped, mappedShape, mappedCfg_regime, mappedCfg_ha,
    mappedCfg_hd, mapped_success⟩

end IsaWitness.Chip.GB10.TranslateScope
