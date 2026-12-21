/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.EntryEvents
public import IsaWitness.Cycle.Interface.Kit
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelConfig
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
public import IsaWitness.Arch.Interface.Exception.Iesb
import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.SeeReset

/-!
# An interrupt entry keeps the EL0 view (Phase C X, entry frame E2)

`InterruptOutcome cls u t` carries an `Iesb.Receipt`: memory is unchanged, and so is every register
outside the interrupt entry footprint. That footprint meets the translation-control locations in
exactly `PSTATE.EL`, `PSTATE.nRW` and `HCR_EL2` (a virtual SError clears `HCR_EL2.VSE`). The level
move EL0 → EL1/EL2 keeps the EL20 configuration (`cfgAt_level`, as in `cfgAt_receipt`); `HCR_EL2`
is an explicit input (`hhcr`, OPEN in the claim: Doug item 6). The EL3 target (option A) is
excluded by `low` (OPEN). So the EL0 read and fetch views at the entry state equal those at `u`.
-/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.ArchFacts IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Cycle
namespace IsaWitness.Std.Leak.AtEL.Irq
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

private theorem separate (el : BitVec 2) (target : el = EL1 ∨ el = EL2) :
    ∀ l ∈ translationControlLocs, l = .pstate .EL ∨ l = .pstate .nRW ∨
      l = .bBitVec_64 .HCR_EL2 ∨
      ∀ y ∈ entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ interruptEntryFp)),
        LocAlg.overlap l y = false := by
  have check : translationControlLocs.all (fun l =>
      decide (l = .pstate .EL) || decide (l = .pstate .nRW) ||
      decide (l = .bBitVec_64 .HCR_EL2) ||
      (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ (entrySub.spe ++ interruptEntryFp))).all
        (fun y => !LocAlg.overlap l y)) = true := by
    rcases target with rfl | rfl <;> decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc]
    using check

private theorem fields (q : EntryQ) (el : BitVec 2) (p : ProcState) :
    (entryPState q el p).EL = el ∧ (entryPState q el p).nRW = 0#1 := by
  unfold entryPState
  cases q.mte <;> cases q.ssbs <;> cases q.bti <;> cases q.uao <;> cases q.panSet <;> cases q.nmi
    <;>
    exact ⟨rfl, rfl⟩

private theorem cfgAt_irq [IsaWitness.ModelIface.Step.StepFacts] {s t : State}
    (user : s.regs.PSTATE.EL = EL0) (a64 : s.regs.PSTATE.nRW = 0#1)
    (off : featureAt s.regs .FEAT_RME = false)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    {el : BitVec 2} (target : el = EL1 ∨ el = EL2) {rec : ExceptionRecord}
    {ret : BitVec 64} {offset : Int}
    (receipt : Receipt { entrySub with spe := entrySub.spe ++ interruptEntryFp } el rec ret offset
      s t)
    (hhcr : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs)
    (va : BitVec 64) : cfgAt t va = cfgAt s va := by
  obtain ⟨q, d, _, _, _, state, _, _, restored, _⟩ := receipt
  refine Eq.trans (cfgAtControlLocal t (W level el s) va ?_).symm (cfgAt_level s user off host el
    target va)
  intro l hl
  rcases separate el target l hl with rfl | rfl | rfl | away
  · have e : t.regs.PSTATE.EL = el := by rw [state]; exact (fields q el _).1
    simp [Loc.copy, PField.get, PField.set, W, level, e]
  · have e : t.regs.PSTATE.nRW = s.regs.PSTATE.nRW := by rw [state, a64]; exact (fields q el _).2
    simp [Loc.copy, PField.get, PField.set, W, level, e]
  · have e : t.regs.bank_BitVec_64 .HCR_EL2 = s.regs.bank_BitVec_64 .HCR_EL2 := hhcr
    simp [Loc.copy, W, level, e, LocAlg.regmap_set_self]
  · have dis := away (.pstate .EL) (by simp [entryFootprint])
    have copy := LocAlg.copy_restore_comm away t.regs s.regs t.regs
    rw [restored, LocAlg.copy_self, restored] at copy
    let r := { s.regs with PSTATE := { s.regs.PSTATE with EL := el } }
    change l.copy t.regs ((Loc.pstate .EL).copy r s.regs) = (Loc.pstate .EL).copy r s.regs
    rw [LocAlg.copy_comm l _ dis, copy]

/-- **E2.** An interrupt entry to EL1/EL2 from an EL0 AArch64 EL20 state, with `HCR_EL2`
unchanged, keeps the EL0 read and fetch views. -/
theorem view_of_interrupt [IsaWitness.ModelIface.Step.StepFacts] {cls : ExceptionClass}
    {u t : State} (h : InterruptOutcome cls u t)
    (user : u.regs.PSTATE.EL = EL0) (a64 : u.regs.PSTATE.nRW = 0#1)
    (off : featureAt u.regs .FEAT_RME = false)
    (host : runVal (TranslationRegime EL0) u = some .Regime_EL20)
    (low : t.regs.PSTATE.EL ≠ 3#2)
    (hhcr : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get u.regs) :
    ∀ x, el0ReadByte? t x = el0ReadByte? u x ∧ el0FetchPA? t x = el0FetchPA? u x := by
  obtain ⟨el, rec, ret, off', hel, -, htel, hR, -⟩ := h
  have target : el = EL1 ∨ el = EL2 := by
    rcases hel with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd htel low
  have hcfg := cfgAt_irq user a64 off host target hR hhcr
  have hmem : t.mem = u.mem := by
    obtain ⟨_, _, _, _, _, _, _, _, _, m, _⟩ := hR
    exact m
  have hmemOf : memOf t = memOf u := by unfold memOf; rw [hmem]
  intro x
  exact ⟨by simp only [el0ReadByte?, hcfg x, hmemOf, hmem],
    by simp only [el0FetchPA?, hcfg x, hmemOf]⟩

/-- `seeReset` writes only `SEE`, which is not a translation-control location. -/
theorem cfgAt_seeReset [IsaWitness.ModelIface.Step.StepFacts] (p : State) (x : BitVec 64) :
    cfgAt (seeReset p) x = cfgAt p x := by
  refine cfgAtControlLocal p (seeReset p) x ?_
  intro l hl
  have hall : translationControlLocs.all (fun l => !(Loc.bInt .SEE).overlaps l) = true := by
    decide +kernel
  have hno : (Loc.bInt .SEE).overlaps l = false := by
    simpa using List.all_eq_true.1 hall l hl
  have h := Shim.IsaWitness.Std.Loc.copy_frame (.bInt .SEE) l hno (seeReset p).regs p.regs
  have e : (Loc.bInt .SEE).copy (seeReset p).regs p.regs = (seeReset p).regs := by
    simp [Loc.copy, seeReset, Register.SEE]
  rw [e] at h
  exact h l (by simp)

/-- **E2 at a cycle start.** The same, for an interrupt measured from `seeReset p` (as the S3
cycle outcomes are), compared with `p` itself. -/
theorem view_of_interrupt_see [IsaWitness.ModelIface.Step.StepFacts] {cls : ExceptionClass}
    {p t : State} (h : InterruptOutcome cls (seeReset p) t)
    (user : (seeReset p).regs.PSTATE.EL = EL0) (a64 : (seeReset p).regs.PSTATE.nRW = 0#1)
    (off : featureAt (seeReset p).regs .FEAT_RME = false)
    (host : runVal (TranslationRegime EL0) (seeReset p) = some .Regime_EL20)
    (low : t.regs.PSTATE.EL ≠ 3#2)
    (hhcr : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get (seeReset p).regs) :
    ∀ x, el0ReadByte? t x = el0ReadByte? p x ∧ el0FetchPA? t x = el0FetchPA? p x := by
  have hv := view_of_interrupt h user a64 off host low hhcr
  have hm : memOf (seeReset p) = memOf p := rfl
  intro x
  refine ⟨(hv x).1.trans ?_, (hv x).2.trans ?_⟩
  · simp only [el0ReadByte?, cfgAt_seeReset p x, hm]
    rfl
  · simp only [el0FetchPA?, cfgAt_seeReset p x, hm]

/-- A defined EL0 configuration implies FEAT_RME is off (`cfgAt` requires `HaveRME () = false`). -/
theorem rmeOff_of_cfgAt [IsaWitness.ModelIface.Step.StepFacts] {s : State} {va : BitVec 64}
    {c : Cfg} (h : cfgAt s va = some c) : featureAt s.regs .FEAT_RME = false := by
  obtain ⟨_, f⟩ := Translate.Proof.cfgAt_facts h
  have off := f.rme
  unfold HaveRME runVal at off
  rw [IsaWitness.Std.feature_run] at off
  exact Option.some.inj off

/-- Agreement on the translation-control locations keeps the EL0 translation regime at a state
whose EL0 configuration is defined somewhere (the regime is the configuration's, and `cfgAt` is
translation-control local). -/
theorem regime_of_tc [IsaWitness.ModelIface.Step.StepFacts] {s s' : State} {va : BitVec 64}
    {c : Cfg} (h : cfgAt s va = some c) (hag : Agree translationControlLocs s.regs s'.regs) :
    runVal (TranslationRegime EL0) s' = runVal (TranslationRegime EL0) s := by
  have h' : cfgAt s' va = some c := (cfgAtControlLocal s s' va hag).trans h
  obtain ⟨_, f⟩ := Translate.Proof.cfgAt_facts h
  obtain ⟨_, f'⟩ := Translate.Proof.cfgAt_facts h'
  rw [f.regime, f'.regime]

end IsaWitness.Std.Leak.AtEL.Irq
