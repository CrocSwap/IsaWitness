/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.Disch

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

/-! # Regression: the frozen d2.5 statements are false (ct-1's counterexample)

With `PSTATE.nRW = 1` (EL0 in AArch32) the walk's `CreateAccDescS1TTW` fails the `GenMPAMatEL`
UsingAArch32
assertion. The d2.5 `InScope` constrained only the access descriptor (`acc.el`, `acc.ss`), not the
machine's
execution state, so `TranslateEquiv` and the L4 obligation `StAccTTW` stated over it were false.
d2.6 / d2.6.1 add the
execution-state guard (`InScope.execEL0`, `aarch64`, `aa64el0`, `noA32`, `curSS`; `L4Hyp.exec`). The
d2.5 statements are
restated here verbatim and refuted. -/

namespace IsaWitness.Std.Translate.Proof.Regress

omit hMF in
/-- `InScope` as frozen at d2.5. -/
structure InScopeD25 (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 =
      false ∧
    acc.tagaccess = false ∧ acc.a32lsmd = false
  s1on : runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true
  noSPE : Register.SPESampleInFlight.get s.regs = false
  debugQuiet : (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) s = some false
  descMem : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧ (a + i) >>> 16 ≠ UART_BASE.toNat

omit hMF in
/-- `TranslateEquiv` as frozen at d2.5. -/
def TranslateEquivD25 : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) (c : Cfg),
    InScopeD25 s va acc c →
    let r := translate c (memOf s) (accessOf acc aligned) va
    match AArch64_TranslateAddress va acc aligned size s with
    | .ok ad s' =>
      ∃ alt ∈ r.alts,
        Agrees s va acc c alt.outcome ad ∧ RegsAfter acc r s s' ∧
        s'.mem = applyUpdate c.ee s.mem alt.update ∧
        memAccesses (s'.events.toList.drop s.events.size) = accessesOf r alt.update ∧
        s'.events.toList.take s.events.size = s.events.toList ∧
        s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
    | .error _ _ => False

omit hMF in
/-- `L4Hyp` as at d2.5 (no execution-state guard). -/
structure L4HypD25 (s s0 : State) (va : BitVec 64) (c : Cfg) (wp0 w : S1TTWParams) : Prop where
  facts : CfgFacts s va c wp0
  regs : s.regs = s0.regs
  proj : wpProj w = wpProj wp0
  disch : w.disch = 0#1

omit hMF in
/-- `StAccTTW` as at d2.5. -/
def StAccTTWD25 : Prop := ∀ s s0 va c wp0 w, L4HypD25 s s0 va c wp0 w →
  ∀ (tl : Bool) (vr : VARange) (acc : AccessDescriptor), RegsFrameOk (CreateAccDescS1TTW tl vr acc)
      s0

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

omit hMF in
protected noncomputable def test : State :=
  let s : State := default
  let r := s.regs
  { s with
    mem := (List.range 8).foldl (fun m a => m.insert a 0#8) s.mem
    regs := { r with
      PSTATE := { r.PSTATE with EL := 0#2, nRW := 1#1 }
      FeatureImpl := Vector.ofFn (fun i =>
        i.val == (num_of_Feature .FEAT_AA64EL0).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL1).toNat ||
        i.val == (num_of_Feature .FEAT_AA64EL3).toNat ||
        i.val == (num_of_Feature .FEAT_MPAM).toNat)
      bank_BitVec_64 := RegMap.set (RegMap.set (RegMap.set (RegMap.set
        (RegMap.set r.bank_BitVec_64 .SCTLR_EL1 1#64)
        .TCR_EL1 16#64) .SCR_EL3 0x401#64) .MAIR_EL1 0xffffffffffffffff#64)
        .MPAM2_EL2 0x8000000000000000#64
      bank_Bool := r.bank_Bool.set .__tlb_enabled false
      bank_Int := r.bank_Int.set .__supported_pa_size 48 } }
open IsaWitness.Std.Translate.Proof.Regress (test)

example : runVal (TranslationRegime EL0) test = some .Regime_EL10 := by rfl
example : (cfgAt test 0#64).isSome = true := by rfl
example : runVal (CreateAccDescS1TTW false .VARange_LOWER default) test = none := by rfl
example : (runVal (AArch64_GetS1TTWParams .Regime_EL10 .SS_NonSecure 0#64) test).isSome = true := by
    rfl

theorem stAccTTW_d25_false : ¬ StAccTTWD25 := by
  intro st
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (show (cfgAt test 0#64).isSome = true by rfl)
  obtain ⟨w, facts⟩ := cfgAt_facts hc
  have hz := facts.zero
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  have hd : w.d128 = 0#1 := hz.1.1.1.1.1.1
  have hw := (disch_ok c.regime facts.v1 0#64).runVal facts.wpRun hd
  obtain ⟨a, after, ha, _⟩ :=
    st test test 0#64 c w w ⟨facts, rfl, rfl, hw⟩ false .VARange_LOWER default test rfl
  have fails : runVal (CreateAccDescS1TTW false .VARange_LOWER default) test = none := by rfl
  unfold runVal at fails
  rw [ha] at fails
  cases fails

/-- The unguarded L4 access-descriptor obligation is false. -/
theorem stAccTTW_false : ¬ StAccTTWD25 :=
  stAccTTW_d25_false


private example :
    ∃ s', CreateAccDescS1TTW false .VARange_LOWER default test =
      .error (.Assertion "sail-inputs/03-v8_base.sail:4029.32-4029.33") s' := by
  exact ⟨_, rfl⟩

omit hMF in
protected def testAcc : AccessDescriptor :=
  { (default : AccessDescriptor) with
    el := 0#2, ss := .SS_NonSecure, acctype := .AccessType_GPR,
    transactional := false, nonfault := false, firstfault := false, ls64 := false,
    tagaccess := false, a32lsmd := false, read := true, write := false }
open IsaWitness.Std.Translate.Proof.Regress (testAcc)

private theorem someCfg : (cfgAt test 0#64).isSome = true := by rfl

omit hMF in
private noncomputable def testCfg : Cfg := (cfgAt test 0#64).get someCfg

private theorem testCfg_eq : cfgAt test 0#64 = some testCfg := by rfl

/-! The test memory maps bytes `0..7` to zero; `memOf` reads absent bytes as zero too, so the spec
sees all-zero
memory. Proved through the `ExtHashMap` insert lemmas: the map itself does not reduce by
`rfl`/`decide`. -/

omit hMF in
private abbrev ins (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) : Std.ExtHashMap Nat (BitVec 8) :=
    m.insert a 0#8

private theorem fold_getD (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (hm : ∀ a, m.getD a 0#8
    = 0#8)
    (a : Nat) : (l.foldl ins m).getD a 0#8 = 0#8 := by
  induction l generalizing m with
  | nil => exact hm a
  | cons x xs ih =>
    refine ih _ fun b => ?_
    simp only [ins, Std.ExtHashMap.getD_insert]
    split
    · rfl
    · exact hm b

private theorem fold_some (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) (hm :
    (m[a]?).isSome) :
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

private theorem test_mem : test.mem = (List.range 8).foldl ins (default : State).mem := rfl

private theorem memOf_test : memOf test = fun _ => 0#8 := by
  funext a
  show test.mem.getD a 0#8 = 0#8
  rw [test_mem]
  refine fold_getD _ _ (fun b => ?_) a
  show (∅ : Std.ExtHashMap Nat (BitVec 8)).getD b 0#8 = 0#8
  exact Std.ExtHashMap.getD_empty

private theorem test_reads : (translate testCfg (memOf test) (accessOf testAcc true) 0#64).reads =
    [0] := by
  rw [memOf_test]; rfl

private example : runVal (AArch64_GenerateDebugExceptions ()) test = some false := by rfl
private example : runVal (HaltOnBreakpointOrWatchpoint ()) test = some false := by rfl

private theorem testInScope : InScopeD25 test 0#64 testAcc testCfg := by
  refine ⟨testCfg_eq, rfl, rfl, Or.inl rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    ⟨⟨false, rfl, Or.inl rfl⟩, rfl⟩, ?_⟩
  intro a ha i hi
  rw [test_reads] at ha
  have ha0 : a = 0 := List.mem_singleton.mp ha
  subst a
  refine ⟨?_, ?_⟩
  · show ((test.mem)[0 + i]?).isSome = true
    rw [test_mem]
    exact fold_mem _ _ _ (List.mem_range.mpr (by omega))
  · have : (0 + i) >>> 16 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
    rw [this]; exact ⟨by decide, by decide⟩

/-! The model's run on the test point ends in an error (the `GenMPAMatEL` assertion,
`sail-inputs/03-v8_base.sail:4029`). Only the kernel evaluates the run: whenever Meta sees a `match`
on the
concrete run (`rfl`, `unfold`, `split`, `simp`), it whnf's the discriminant and exceeds 12 GB. -/

omit hMF in
/-- Whether a run ended in an error. -/
def isErrOf {ε σ α : Type} (r : EStateM.Result ε σ α) : Bool :=
  match r with
  | .ok _ _ => false
  | .error _ _ => true

theorem exists_of_isErrOf {ε σ α : Type} (r : EStateM.Result ε σ α) (h : isErrOf r = true) :
    ∃ e s, r = .error e s := by
  cases r with
  | ok a s => cases h
  | error e s => exact ⟨e, s, rfl⟩

theorem translateFailsD25 : isErrOf (AArch64_TranslateAddress 0#64 testAcc true 8 test) = true := by
  decide +kernel

/-- Symbolic step: an in-scope point where the run errors refutes the d2.5 statement. Kept generic
so Meta never
sees the concrete run. -/
theorem not_translateEquivD25_of_err {s : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned
    : Bool}
    {size : Int} {c : Cfg} (I : InScopeD25 s va acc c)
    (h : isErrOf (AArch64_TranslateAddress va acc aligned size s) = true) : ¬ TranslateEquivD25 :=
        by
  intro equiv
  have outcome := equiv s va acc aligned size c I
  obtain ⟨e, s', he⟩ := exists_of_isErrOf _ h
  rw [he] at outcome
  exact outcome

theorem translateEquiv_d25_false : ¬ TranslateEquivD25 :=
  not_translateEquivD25_of_err testInScope translateFailsD25

end IsaWitness.Std.Translate.Proof.Regress
