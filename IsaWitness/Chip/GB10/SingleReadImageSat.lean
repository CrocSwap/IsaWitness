/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.FaultFrameSat
public import IsaWitness.Std.Cycle.Proof.OrderedCutImage
import all IsaWitness.Std.UserView.ProjStep.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.UserView IsaWitness.Chip.GB10.S3StoreCallsSat
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000

@[expose] public section

/-- The ordinary flat load, with absent bytes read as zero. -/
def readImage (s : State) (va : BitVec 64) (n : Nat) : BitVec (n * 8) :=
  BitVec.ofNat (n * 8)
    ((List.range n).foldr (fun i acc => (imageByte s (va + BitVec.ofNat 64 i)).toNat + 256 * acc) 0)

noncomputable def readHandler : Handler
  | _, .mem (.read va n _), s => .ok (readImage s va n) s
  | _, c, s => c.run s

def readProg (a : AccessDescriptor) : Prog :=
  .call (fun _ => .mem (.read (B + BitVec.ofNat 64 0) 8 a)) (fun _ => .done)

/-- Out-of-range real load versus the flat load. No completed data byte,
and every byte still readable at entry already had its observed value. -/
theorem single_read_image_sat (f : State) :
    ∃ (t : State) (a : AccessDescriptor),
      CutCoupled readHandler plainAccsR plainWritesR (readProg a) s0 f ∧
      Prog.runWith (fun c => c.run) (readProg a) s0 = .error (.User (.Error_ExceptionTaken ())) t ∧
      Prog.runWith readHandler (readProg a) f = .ok () f ∧
      MemAbortCut s0 t [(false, B + BitVec.ofNat 64 0, 8)] 0 [] ∧ runBytes s0 t = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s0 q = some b := by
  obtain ⟨a, t, -, ab, pref, trace, frame⟩ := gb10_read_abort_frame
  have empty : runBytes s0 t = [] := by rw [runBytes, trace]; rfl
  have cut : MemAbortCut s0 t [(false, B + BitVec.ofNat 64 0, 8)] 0 [] :=
    ⟨⟨pref, Nat.zero_le _, by simp [empty], rfl, fun q _ b => frame q b⟩, by decide +kernel⟩
  have hab : (Call.mem (.read (B + BitVec.ofNat 64 0) 8 a)).run s0 =
      .error (.User (.Error_ExceptionTaken ())) t := ab
  refine ⟨t, a, ?_, ?_, rfl, cut, empty, frame⟩
  · exact CutCoupled.call_abort (v := readImage f (B + BitVec.ofNat 64 0) 8)
      (g := f) (i := 0) (wr := []) (t := t) rfl hab cut ⟨[], rfl⟩
  · simp only [readProg, Prog.runWith, hab]

end

end IsaWitness.Chip.GB10.SplitStore

