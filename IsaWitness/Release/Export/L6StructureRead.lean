/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ReadCalls
public import IsaWitness.Release.Export.L6SveEsr
public import IsaWitness.Release.Export.L6Retry
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.Export.L6Faults
namespace IsaWitness.Release.L6.L5A
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Std.SveV1

theorem DataEntry.ec24 {r x u : State} (h : ExecW r x) (trace : DataEntry x u) :
    ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24 := by
  have ec : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts := inferInstance
  have feat : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts := inferInstance
  have phase := h.1
  have latch := h.2.1.2
  obtain ⟨el, rec, s, levels, kind, regs, ht, receipt⟩ := trace
  have ha : ThisInstrA64 s.regs := regs.symm ▸ latch
  have user := phase.1.user
  have bank : Boundary.entryEsr u = u.regs.bank_BitVec_64 (esrOf el) := by
    unfold Boundary.entryEsr
    rw [ht]; rcases levels with rfl | rfl <;> rfl
  obtain ⟨q, _, reads, _, _, _, _, esr, _⟩ := receipt
  have rep : reports rec = true := by simp only [reports, kind]; rfl
  rw [bank, esr rep]
  have lower : s.regs.PSTATE.EL.toNat < el.toNat := by
    rw [regs, user.el0]; rcases levels with rfl | rfl <;> decide
  have mode := feat.usingAArch32_false s (by rw [regs]; exact user.aarch64)
    (by simp [regs, user.aa64el0])
  have enc : s.regs.«__ThisInstrEnc» ≠ .__T16 := by
    unfold ThisInstrA64 at ha
    rw [ha]; intro h; cases h
  have cls := ec.exceptionClassLowerV2 .Exception_DataAbort 36 el s rfl lower mode enc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
  obtain ⟨_, ok, _⟩ := query rep
  have same : entryExc el rec q.nv2 = rec := by
    have ne : (Exception.Exception_DataAbort == Exception.Exception_NV2DataAbort) =
        false := by decide
    simp [entryExc, kind, ne]
  rw [same, kind] at ok
  obtain ⟨_, actual, _⟩ := cls
  rw [ok] at actual
  have hq : q.ec = (36 : Int) := by
    injection actual with eq
    exact congrArg Prod.fst eq
  rw [esrValue_class, hq]
  decide

theorem read_result {W : Footprint} {x s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} (hi : ExecInvW W x s) (hp : MemReadPremise s va n acc) :
    (∃ v t, Mem_read va n acc s = .ok v t ∧ ExecInvW W x t ∧ t.regs = s.regs) ∨
    ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s ∧
      ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 := by
  have res := IsaWitness.Release.Export.L6ReadCalls.readFrame hi hp
  cases he : Mem_read va n acc s with
  | ok v t =>
    rw [he] at res
    exact .inl ⟨v,t,rfl,res⟩
  | error e t =>
    rw [he] at res
    cases e with
    | User e =>
      obtain ⟨_, done⟩ := res
      split at done
      · rename_i ht
        have eq : e = .Error_ExceptionTaken () := by
          cases e <;> first | rfl | contradiction
        subst e
        exact .inr ⟨t,rfl,done.1,done.2.1,done.2.2.ec24 hi.1.1⟩
      · contradiction
    | _ => contradiction


theorem structureAbortEC {W : Footprint} {x s t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {e : Sail.Error exception}
    (back : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (hi : ExecInvW W x s)
    (q : ReadQ s n acc) (err : Mem_read va n acc s = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧ CycleEpilogueReady t ∧ projRegs t = projRegs s ∧
      ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 := by
  have leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have hp := leaves.memReadPremise_of_readQ_any (va := va) back mem hi q
  rcases read_result hi hp with ⟨_, _, good, _⟩ | ⟨_, bad, facts⟩
  · cases err.symm.trans good
  · cases err.symm.trans bad
    exact ⟨rfl, facts⟩

end IsaWitness.Release.L6.L5A
