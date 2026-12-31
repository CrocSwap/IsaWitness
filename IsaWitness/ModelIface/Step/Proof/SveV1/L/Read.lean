/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadWalkVA
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Memory

public section
namespace IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open Leak Leak.TypedMem Translate
set_option autoImplicit false

/-- Invert a successful physical byte read. Backing follows from success, and
the sole new event is the actual SVE read, including streaming and non-temporal flags. -/
theorem loadPhysicalResult [IsaWitness.ModelIface.Step.StepFacts]
    {ad : AddressDescriptor} {acc : AccessDescriptor} {s t : State}
    {ti : Option TranslationInfo} {ret : PhysMemRetStatus} {v : BitVec 8}
    (kind : acc.acctype = .AccessType_SVE)
    (ram : isMMIO ad.paddress.address.toNat = false)
    (run : PhysMemRead ad 1 acc ti s = .ok (ret,v) t) :
    ret = CreatePhysMemRetStatus .Fault_None ∧
    s.mem.get? ad.paddress.address.toNat = some v ∧
    t = { s with events := s.events.push (.memRead ad.paddress.address.toNat 1
      (some ad.vaddress.toNat) (.AK_arch (if IsaWitness.ReadKind.nt acc then .SAcc_NT_SVE acc.streamingsve
        else .SAcc_SVE acc.streamingsve)) false) } := by
  have uart := (readDataPage ram).2
  rw [PhysMemRead.eq_def] at run
  dsimp only at run
  split at run
  · next h => rw [Bool.and_eq_true] at h; exact absurd h.1 (by decide)
  split at run
  · next h => exact absurd h (by exact Bool.eq_false_iff.mp uart)
  obtain ⟨out,u,read,post⟩ := bind_ok_elim run
  obtain ⟨value,rfl,eq,bytes⟩ := read_request_ok
    (read_request acc ti 1 ad.vaddress ad.paddress.address) s u out read
  obtain ⟨pair,rfl⟩ := pure_ok_elim post
  cases pair
  refine ⟨rfl, ?_, ?_⟩
  · cases backed : s.mem.get? ad.paddress.address.toNat <;>
      simp only [PreSail.readBytes, PreSail.readByte, afterRead, read_request, bind,
        EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, backed, pure,
        EStateM.pure] at bytes
    · cases bytes
    · cases bytes; rfl
  · rw [← IsaWitness.ReadKind.sve acc kind]
    exact eq

theorem loadPhysicalTrace [IsaWitness.ModelIface.Step.StepFacts]
    {ad : AddressDescriptor} {acc : AccessDescriptor} {s t : State}
    {ti : Option TranslationInfo} {ret : PhysMemRetStatus} {v : BitVec 8}
    (kind : acc.acctype = .AccessType_SVE)
    (ram : isMMIO ad.paddress.address.toNat = false)
    (run : PhysMemRead ad 1 acc ti s = .ok (ret,v) t) :
    ret = CreatePhysMemRetStatus .Fault_None ∧ EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = [(some ad.vaddress.toNat, 1, false)] ∧
    t.mem = s.mem ∧ t.regs = s.regs ∧ t.mem.get? ad.paddress.address.toNat = some v := by
  obtain ⟨status, byte, rfl⟩ := loadPhysicalResult kind ram run
  let ev := Event.memRead ad.paddress.address.toNat 1 (some ad.vaddress.toNat)
    (.AK_arch (if IsaWitness.ReadKind.nt acc then .SAcc_NT_SVE acc.streamingsve
        else .SAcc_SVE acc.streamingsve)) false
  let u := { s with events := s.events.push ev }
  have log : u.events.toList = s.events.toList ++ [ev] := by simp [u]
  refine ⟨status, EventsPrefix.of_append log, ?_, rfl, rfl, byte⟩
  rw [eventDelta_of_append (s := s) (t := u) log]
  change dataVATraceV3 [.memRead ad.paddress.address.toNat 1 (some ad.vaddress.toNat)
    (.AK_arch (if IsaWitness.ReadKind.nt acc then .SAcc_NT_SVE acc.streamingsve
        else .SAcc_SVE acc.streamingsve)) false] = _
  cases IsaWitness.ReadKind.nt acc <;> rfl

end IsaWitness.Std.SveV1
