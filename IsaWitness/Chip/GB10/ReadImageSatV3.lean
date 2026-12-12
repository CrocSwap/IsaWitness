/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SingleReadImageSat
import all IsaWitness.Chip.GB10.FaultFrameSat
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityFrameV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3
import all IsaWitness.Std.UserView.ProjStep.Defs
public import IsaWitness.Chip.GB10.S3OorWitness
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.QuantityFrame
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import IsaWitness.Std.Arch.Translate.Internal.Facts
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.S3StoreCallsSat
set_option autoImplicit false
open IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3ReadCrossSat
set_option maxRecDepth 100000 in
/-- The same fault for the corresponding eight-byte GPR load. -/
public theorem gb10_read_abort_frameV3 :
    ∃ (a : AccessDescriptor) (t : State), DataLoadAcc a ∧
      (Mem.Call.read (B + BitVec.ofNat 64 0) 8 a).run s0 = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s0 t ∧ dataVATraceV3 (eventDelta s0 t) = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s0 q = some b := by
  obtain ⟨t, ab, pref, trace, frame⟩ := read_quantity_frameV3 (n := 8) s0_inv
    (raccScope 0 (by decide)) host raccData s0_memory (by decide +kernel)
    (by decide) (by unfold inQuantity16; decide +kernel) raccNotOrdered
    (.inr (reads_oor _ (raccOor 0 (by decide) _)))
    (faults_oor _ (raccOor 0 (by decide) _))
  exact ⟨racc, t, raccData, ab, pref, trace, frame⟩
end IsaWitness.Chip.GB10.S3StoreCallsSat

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.UserView IsaWitness.Chip.GB10.S3StoreCallsSat
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000

public section
/-- Out-of-range real load versus the flat load. No completed data byte,
and every byte still readable at entry already had its observed value. -/
theorem single_read_image_satV3 (f : State) :
    ∃ (t : State) (a : AccessDescriptor),
      CutCoupled readHandler plainAccsR plainWritesR (readProg a) s0 f ∧
      Prog.runWith (fun c => c.run) (readProg a) s0 = .error (.User (.Error_ExceptionTaken ())) t ∧
      Prog.runWith readHandler (readProg a) f = .ok () f ∧
      NoSveData s0 t ∧ MemFaultCutV3 s0 t [(false, B + BitVec.ofNat 64 0, 8)] 0 [] ∧ runBytesV3 s0 t = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s0 q = some b := by
  obtain ⟨a, t, -, ab, pref, trace, frame⟩ := gb10_read_abort_frameV3
  have ns := noSveData_of_traceNilV3 trace
  have empty3 : runBytesV3 s0 t = [] := by rw [runBytesV3, trace]; rfl
  have empty : runBytes s0 t = [] := (runBytesV3_eq ns).symm.trans empty3
  have cut : MemAbortCut s0 t [(false, B + BitVec.ofNat 64 0, 8)] 0 [] :=
    ⟨⟨pref, Nat.zero_le _, by simp [empty], rfl, fun q _ b => frame q b⟩, by decide +kernel⟩
  have hab : (Call.mem (.read (B + BitVec.ofNat 64 0) 8 a)).run s0 =
      .error (.User (.Error_ExceptionTaken ())) t := ab
  refine ⟨t, a, ?_, ?_, rfl, ns, (cut.toV3 ns).1, empty3, frame⟩
  · exact CutCoupled.call_abort (v := readImage f (B + BitVec.ofNat 64 0) 8)
      (g := f) (i := 0) (wr := []) (t := t) rfl hab cut ⟨[], rfl⟩
  · simp only [readProg, Prog.runWith, hab]

end

end IsaWitness.Chip.GB10.SplitStore
