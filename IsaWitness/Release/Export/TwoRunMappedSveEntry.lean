/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Read
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Registers
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Shape
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DataAbort
public import IsaWitness.Release.Export.SveV1.V.Byte
import IsaWitness.ModelIface.Step.Export.TwoRunMappedAbort
import IsaWitness.Release.TwoRun.SveAbortReady
import IsaWitness.Release.Export.FetchOccupancy
import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.SveV1.V.End
public import IsaWitness.Release.Export.SveV1.V.Trap
public import IsaWitness.Release.Export.SveV1.L.Entry
import IsaWitness.Release.Export.UserSplitFrame
import IsaWitness.ModelIface.Step.Export.UserFaultConfig
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts

/- Single-run witnesses. The byte case transfers profiling answers from the mapped
   start state to the faulting state using the two-run agreement API. -/
public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.Std.Exception
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start storeAcc)
open IsaWitness.Release.Instruction.Lanes
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false
open IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort
namespace IsaWitness.Release.SveEntryOccupancy
open IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
  (cycleEndRouting_iff cycleEpilogueReady_iff userEnd_ok_of_ready)

private theorem entryAt (s before : State) (addr : BitVec 64) (fault : FaultRecord)
    (ready : CycleExecReady s) (frame : ExecFrame s.regs) (sameRegs : before.regs = s.regs)
    (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false) :
    ∃ z, AArch64_Abort addr fault before = .error (.User (.Error_ExceptionTaken ())) z ∧
      SveAbortTrace addr fault.access s.regs z ∧
      ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry : State),
        entry.regs = s.regs ∧ Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
        AArch64_TakeException el rec s.regs._PC 0 entry =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Register.SPESampleInFlight.get z.regs = false ∧ ∃ t, userEnd z = .ok () t := by
  haveI := stepSupplier
  have not16 : s.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [frame.2]
    intro h
    cases h
  obtain ⟨el, rec, entry, z, lvl, ty, same, _, _, ev, ctx, quiet, taken, run, target,
      receipt, _, _, idle, step⟩ :=
    IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DataAbort.dataAbort_take_log s before addr fault ready
      frame.1.1 frame.1.2.1 frame.1.2.2 not16 sameRegs shape data
  let hook := { entry with events := before.events }
  have record : take_exception (some fault) hook = .ok () entry := by
    have eq : { entry with events := before.events.push (.takeException (some fault)) } =
        entry := by rw [← ev]
    exact congrArg (fun u => EStateM.Result.ok () u) eq
  rw [sameRegs] at taken receipt
  exact ⟨z, run, ⟨fault, before, hook, entry, rec, el, sameRegs, shape, rfl, run,
    same, record, ty,
    lvl, taken, target, receipt⟩, el, rec, entry, same, ctx, quiet, taken, idle,
    userEnd_ok_of_ready ((cycleEpilogueReady_iff z).mpr
      ⟨idle, fun h => (cycleEndRouting_iff z).mpr (step h)⟩)⟩

private theorem abortEntry (s : State) (ready : CycleExecReady s) (frame : ExecFrame s.regs) :
    ∃ (a : AccessDescriptor) (z : State), SveAbortTrace 0x1000#64 a s.regs z ∧
      ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry : State),
        entry.regs = s.regs ∧ Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
        AArch64_TakeException el rec s.regs._PC 0 entry =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        Register.SPESampleInFlight.get z.regs = false ∧ ∃ t, userEnd z = .ok () t := by
  let a : AccessDescriptor :=
    { storeAcc with acctype := .AccessType_SVE, read := true, write := false, ls64 := false }
  let fault : FaultRecord :=
    { (default : FaultRecord) with
      statuscode := .Fault_Translation, level := 3, secondstage := false, access := a,
      gpcf := { (default : FaultRecord).gpcf with gpf := .GPCF_None } }
  have shape : TranslationFaultShape fault :=
    ⟨.inl rfl, by change (0 : Int) ≤ 3; decide, by change (3 : Int) ≤ 3; decide, rfl, rfl, rfl⟩
  obtain ⟨z, _, trace, rest⟩ := entryAt s s 0x1000#64 fault ready frame rfl shape rfl
  exact ⟨a, z, trace, rest⟩

private theorem firstAbort : ∃ z, Mem_read Byte.va 1 Byte.acc Byte.u =
    .error (.User (.Error_ExceptionTaken ())) z ∧
    SveAbortTrace Byte.va Byte.acc Byte.u.regs z := by
  have frame : ExecFrame Byte.u.regs :=
    ⟨⟨Split.frame.1.1, Split.frame.1.2⟩, rfl⟩
  have data : (Byte.desc.fault.access.acctype == .AccessType_IFETCH) = false := by
    rw [IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Shape.access]
    rfl
  obtain ⟨z, ab, trace, _⟩ :=
    entryAt Byte.u Byte.pre Byte.va Byte.desc.fault IsaWitness.Release.SveEntryReadiness.ready
       frame IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Registers.regs IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Shape.shape data
  rw [IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Shape.access] at trace
  exact ⟨z, IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Read.readFault ab, trace⟩

theorem abortSaved : ∃ va a r z, SveAbortTrace va a r z := by
  obtain ⟨a, z, trace, _⟩ := abortEntry start Split.ready Split.frame
  exact ⟨_, a, _, z, trace⟩

theorem trap : ∃ r z, SveGateReceipt r z ∨ ∃ va a, SveAbortTrace va a r z := by
  obtain ⟨va, a, r, z, trace⟩ := abortSaved
  exact ⟨r, z, .inr ⟨va, a, trace⟩⟩

theorem loadTakenZ : ∃ (s t before z : State)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (e : exception),
    Iesb.EntryCtx el before ∧ CatchQuiet before ∧ CycleSynchronousEntryConfig before.regs ∧
    before.regs.PSTATE.EL = EL0 ∧ SimdLength.lengthAt before.regs = 128 ∧
    before.regs._Z = s.regs._Z ∧
    AArch64_TakeException el rec ret off before = .error (.User e) z ∧
    t.regs._Z = z.regs._Z := by
  obtain ⟨_, z, _, el, rec, entry, same, ctx, quiet, taken, _⟩ :=
    abortEntry start Split.ready Split.frame
  refine ⟨start, z, entry, z, el, rec, _, _, _, ctx, quiet, ?_, ?_, ?_, ?_, taken, rfl⟩
  · rw [same]
    exact Split.frame.1
  · rw [same]
    rfl
  · rw [same]
    decide +kernel
  · rw [same]
open IsaWitness.Std.Cycle IsaWitness.Chip IsaWitness.Chip.GB10

theorem loadExecTakenZ :
    ∃ (s f x before z t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (w : BitVec 32) (el : BitVec 2)
      (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (e : exception) (see : Int),
      FetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ ReachExec s f x drawn w ∧
      before.regs = Register.SEE.set see x.regs ∧ Iesb.EntryCtx el before ∧
      CatchQuiet before ∧ CycleSynchronousEntryConfig before.regs ∧
      AArch64_TakeException el rec ret off before = .error (.User e) z ∧
      Register.SPESampleInFlight.get z.regs = false ∧ userEnd z = .ok () t := by
  obtain ⟨s, f, x, c, acc, drawn, w, hyp, mt, reach, mem⟩ :=
    IsaWitness.Release.InstructionOccupancy.fetchReached
  obtain ⟨ready, _, _, inv⟩ := sveFetchFrame hyp reach mem
  have frame : ExecFrame x.regs := inv.1.1.2.1
  obtain ⟨_, z, _, el, rec, entry, same, ctx, quiet, taken, idle, t, done⟩ :=
    abortEntry x ready frame
  refine ⟨s, f, x, entry, z, t, c, acc, drawn, w, el, rec, _, _, _, Register.SEE.get x.regs,
    hyp, mt, reach, ?_, ctx, quiet, ?_, taken, idle, done⟩
  · rw [same]
    exact (LocAlg.copy_self (.bInt .SEE) x.regs).symm
  · rw [same]
    exact frame.1

private theorem byteCall {s z : State} {a : AccessDescriptor} {va : BitVec 64}
    (k : BitVec 8 → Prog) (run : Mem_read va 1 a s = .error (.User (.Error_ExceptionTaken ())) z) :
    (Prog.call (fun _ => .mem (.read va 1 a)) k).run s =
      .error (.User (.Error_ExceptionTaken ())) z := by
  rw [Prog.run]
  change (Mem_read va 1 a >>= fun v => (k v).run) s = _
  simp only [bind, EStateM.bind, run]

private theorem firstLane {p vl : Nat} (m : BitVec p) (zt : Fin 32) (n : Nat)
    (addr : Int → BitVec 64) (a : AccessDescriptor) (d : BitVec 8) (i : BitVec vl)
    (s z : State) (active : Mask.active m 8 ((0 : Nat) : Int) = true)
    (run : Mem_read (addr 0) 1 a s = .error (.User (.Error_ExceptionTaken ())) z) :
    (Bytes.load m zt (n+1) addr a d i).run s = .error (.User (.Error_ExceptionTaken ())) z := by
  rw [Bytes.load, Bytes.walk, Bytes.loadStep, ite_eq_left active]
  exact byteCall _ run

theorem byteFaultEntry : ∃ (vl : Nat) (u z : State),
    (∃ x, Ld1bBi.AbortTrace x vl u z) ∨ ∃ x, St1bBi.St1bBiFault x vl u z := by
  obtain ⟨z, run, trace⟩ := firstAbort
  let x : Ld1bBi.Fields := ⟨0, 0, 31, 0⟩
  refine ⟨128, Byte.u, z, Or.inl ⟨x, Byte.u, storeAcc, 0#8, 0#128, rfl, rfl, ?_, ?_⟩⟩
  · apply firstLane (n := 15)
    · decide +kernel
    · exact run
  · exact ⟨0, Byte.u, Nat.le_refl _, by decide, by decide +kernel, rfl, run, trace⟩

end IsaWitness.Release.SveEntryOccupancy
end
