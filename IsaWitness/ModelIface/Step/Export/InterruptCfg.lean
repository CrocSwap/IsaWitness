/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Fault.EntryEvents
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Fault.LevelConfig
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.ProgramRunUser
/-!
# [X] An interrupt entry keeps the EL0 configuration (lane W, export)

`Irq.view_of_interrupt` (`InterruptView`) concludes only the EL0 read and fetch views; its
configuration step (`cfgAt_irq`) is private there. `cfgAt_of_interrupt` exports that step, with the
memory: an interrupt entry to EL1/EL2 from an EL0 AArch64 EL20 state, with `HCR_EL2` unchanged, has
the entry state's EL0 configuration at every VA and its memory. So every view built from `cfgAt`
and memory (e.g. the full EL0 map, write permissions included) is the entry state's. The proof is
`cfgAt_irq`'s, verbatim.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.ArchFacts IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Cycle
public section
namespace IsaWitness.Std.Leak.AtEL.IrqCfg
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
    rcases target with h | h <;> subst h <;> decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc]
    using check

private theorem fields (q : EntryQ) (el : BitVec 2) (p : ProcState) :
    (entryPState q el p).EL = el ∧ (entryPState q el p).nRW = 0#1 := by
  unfold entryPState
  cases q.mte <;> cases q.ssbs <;> cases q.bti <;> cases q.uao <;> cases q.panSet <;> cases q.nmi
    <;>
    exact ⟨rfl, rfl⟩

/-- **E2, configuration form.** An interrupt entry to EL1/EL2 from an EL0 AArch64 EL20 state, with
`HCR_EL2` unchanged, keeps the EL0 translation configuration at every VA, and the memory (the
configuration step of `Irq.view_of_interrupt`, exported). -/
theorem cfgAt_of_interrupt [IsaWitness.ModelIface.Step.StepFacts] {cls : ExceptionClass}
    {u t : State} (h : InterruptOutcome cls u t)
    (user : u.regs.PSTATE.EL = EL0) (a64 : u.regs.PSTATE.nRW = 0#1)
    (off : featureAt u.regs .FEAT_RME = false)
    (host : runVal (TranslationRegime EL0) u = some .Regime_EL20)
    (low : t.regs.PSTATE.EL ≠ 3#2)
    (hhcr : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get u.regs) :
    (∀ va, cfgAt t va = cfgAt u va) ∧ t.mem = u.mem := by
  obtain ⟨el, rec, ret, off', hel, -, htel, receipt, -⟩ := h
  have target : el = EL1 ∨ el = EL2 := by
    rcases hel with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst h; exact absurd htel low
  have hmem : t.mem = u.mem := by
    obtain ⟨_, _, _, _, _, _, _, _, _, m, _⟩ := receipt
    exact m
  refine ⟨fun va => ?_, hmem⟩
  obtain ⟨q, d, _, _, _, state, _, _, restored, _⟩ := receipt
  refine Eq.trans (cfgAtControlLocal t (W level el u) va ?_).symm (cfgAt_level u user off host el
    target va)
  intro l hl
  rcases separate el target l hl with e1 | e1 | e1 | away
  · subst e1
    have e : t.regs.PSTATE.EL = el := by rw [state]; exact (fields q el _).1
    simp [Loc.copy, PField.get, PField.set, W, level, e]
  · subst e1
    have e : t.regs.PSTATE.nRW = u.regs.PSTATE.nRW := by rw [state, a64]; exact (fields q el _).2
    simp [Loc.copy, PField.get, PField.set, W, level, e]
  · subst e1
    have e : t.regs.bank_BitVec_64 .HCR_EL2 = u.regs.bank_BitVec_64 .HCR_EL2 := hhcr
    simp [Loc.copy, W, level, e, LocAlg.regmap_set_self]
  · have dis := away (.pstate .EL) (by simp [entryFootprint])
    have copy := LocAlg.copy_restore_comm away t.regs u.regs t.regs
    rw [restored, LocAlg.copy_self, restored] at copy
    let r := { u.regs with PSTATE := { u.regs.PSTATE with EL := el } }
    change l.copy t.regs ((Loc.pstate .EL).copy r u.regs) = (Loc.pstate .EL).copy r u.regs
    rw [LocAlg.copy_comm l _ dis, copy]

end IsaWitness.Std.Leak.AtEL.IrqCfg
end
