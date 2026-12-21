/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DataAbort
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.EntryEvents
public import IsaWitness.Cycle.Interface.Kit
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelConfig
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
public import IsaWitness.Arch.Interface.Exception.Iesb
import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.ArchFacts IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

private theorem separate (el : BitVec 2) (target : el = EL1 ∨ el = EL2) :
    ∀ l ∈ translationControlLocs, l = .pstate .EL ∨ l = .pstate .nRW ∨
      ∀ y ∈ entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe),
        LocAlg.overlap l y = false := by
  have check : translationControlLocs.all (fun l =>
      decide (l = .pstate .EL) || decide (l = .pstate .nRW) ||
      (entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)).all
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

/-- An AArch64 exception receipt preserves the EL20 configuration of the
EL0 view, including across the PSTATE.EL write. -/
theorem cfgAt_receipt [IsaWitness.ModelIface.Step.StepFacts] {s t : State} (user : s.regs.PSTATE.EL
  = EL0)
    (a64 : s.regs.PSTATE.nRW = 0#1) (off : featureAt s.regs .FEAT_RME = false)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    {el : BitVec 2} (target : el = EL1 ∨ el = EL2) {rec : ExceptionRecord}
    {ret : BitVec 64} {offset : Int} (receipt : Receipt entrySub el rec ret offset s t)
    (va : BitVec 64) : cfgAt t va = cfgAt s va := by
  obtain ⟨q, d, _, _, _, state, _, _, restored, _⟩ := receipt
  refine Eq.trans (cfgAtControlLocal t (W level el s) va ?_).symm (cfgAt_level s user off host el
    target va)
  intro l hl
  rcases separate el target l hl with rfl | rfl | away
  · have e : t.regs.PSTATE.EL = el := by rw [state]; exact (fields q el _).1
    simp [Loc.copy, PField.get, PField.set, W, level, e]
  · have e : t.regs.PSTATE.nRW = s.regs.PSTATE.nRW := by rw [state, a64]; exact (fields q el _).2
    simp [Loc.copy, PField.get, PField.set, W, level, e]
  · have dis := away (.pstate .EL) (by simp [entryFootprint])
    have copy := LocAlg.copy_restore_comm away t.regs s.regs t.regs
    rw [restored, LocAlg.copy_self, restored] at copy
    let r := { s.regs with PSTATE := { s.regs.PSTATE with EL := el } }
    change l.copy t.regs ((Loc.pstate .EL).copy r s.regs) = (Loc.pstate .EL).copy r s.regs
    rw [LocAlg.copy_comm l _ dis, copy]
end IsaWitness.Std.Leak.AtEL

open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false

theorem dataAbort_ready [IsaWitness.ModelIface.Step.StepFacts]
    {s before : State} (h : CycleExecReady s ∧ ExecFrame s.regs)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (host : c.regime = .Regime_EL20) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (rb : before.regs = s.regs) {fault : FaultRecord}
    (shape : TranslationFaultShape fault) (access : fault.access = acc) :
    ∃ t, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.events = before.events.push (.takeException (some fault)) ∧ t.mem = before.mem ∧
      ∀ q, cfgAt t q = cfgAt s q := by
  have frame := h.2
  have not16 : s.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [frame.2]; intro e; cases e
  obtain ⟨el, rec, entry, t, lvl, _, same, hm, _, ev, ctx, quiet, take, run, _, hr, _⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log s before va fault h.1
      frame.1.1 frame.1.2.1 frame.1.2.2 not16 rb shape (by rw [access]; exact data)
  have log := takeException_events el rec _ _ entry t ctx quiet _ take
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := id hr
  refine ⟨t, run, log.trans ev, mem.trans hm, ?_⟩
  have here := cfgAt_some_of_regs scope.cfg same
  obtain ⟨_, fact⟩ := cfgAt_facts here
  intro q
  exact (cfgAt_receipt (by rw [same]; exact scope.execEL0)
    (by rw [same]; exact scope.aarch64) (by rw [same]; exact h.1.2.1)
    (by rw [← host]; exact fact.regime) lvl hr q).trans (cfgAt_regs_only s entry q same)

theorem dataAbort_frame [IsaWitness.ModelIface.Step.StepFacts]
    {x s before : State} (h : ExecW x s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (host : c.regime = .Regime_EL20) (data : (acc.acctype == .AccessType_IFETCH) = false)
    (rb : before.regs = s.regs) {fault : FaultRecord}
    (shape : TranslationFaultShape fault) (access : fault.access = acc) :
    ∃ t, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.events = before.events.push (.takeException (some fault)) ∧ t.mem = before.mem ∧
      ∀ q, cfgAt t q = cfgAt s q :=
  dataAbort_ready ⟨h.1,h.2.1⟩ scope host data rb shape access

end IsaWitness.Std.Leak.AtEL
