/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.LevelConfig
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryLocations
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryLocations
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.ArchFacts IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

private theorem fields (q : EntryQ) (el : BitVec 2) (p : ProcState) :
    (entryPState q el p).EL = el ∧ (entryPState q el p).nRW = 0#1 := by
  unfold entryPState
  cases q.mte <;> cases q.ssbs <;> cases q.bti <;> cases q.uao <;> cases q.panSet <;> cases q.nmi <;>
    exact ⟨rfl, rfl⟩

/-- An AArch64 exception receipt preserves the EL20 configuration of the
EL0 view, including across the PSTATE.EL write. -/
public theorem cfgAt_receipt {s t : State} (user : s.regs.PSTATE.EL = EL0)
    (a64 : s.regs.PSTATE.nRW = 0#1) (off : featureAt s.regs .FEAT_RME = false)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    {el : BitVec 2} (target : el = EL1 ∨ el = EL2) {rec : ExceptionRecord}
    {ret : BitVec 64} {offset : Int} (receipt : Receipt entrySub el rec ret offset s t)
    (va : BitVec 64) : cfgAt t va = cfgAt s va := by
  obtain ⟨q, d, _, _, _, state, _, _, restored, _⟩ := receipt
  refine Eq.trans (cfgAtControlLocal t (W level el s) va ?_).symm (cfgAt_level s user off host el target va)
  intro l hl
  rcases separate el target l hl with rfl | rfl | away
  · have e : t.regs.PSTATE.EL = el := by rw [state]; exact (fields q el _).1
    simp [Loc.copy, PField.get, PField.set, W, level, e]
  · have e : t.regs.PSTATE.nRW = s.regs.PSTATE.nRW := by rw [state, a64]; exact (fields q el _).2
    simp [Loc.copy, PField.get, PField.set, W, level, e]
  · have dis := away (.pstate .EL) (by simp [entryFootprint])
    have copy := Cycle.Proof.copy_eq_of_restore_disj away restored
    let r := { s.regs with PSTATE := { s.regs.PSTATE with EL := el } }
    change l.copy t.regs ((Loc.pstate .EL).copy r s.regs) = (Loc.pstate .EL).copy r s.regs
    rw [LocAlg.copy_comm l _ dis, copy]
end IsaWitness.Std.Leak.AtEL
