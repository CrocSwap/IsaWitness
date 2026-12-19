/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedSingleNoSve
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCall
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false

theorem byteWrites_zero (va : BitVec 64) {m : Nat} (v : BitVec m) : byteWrites va v 0 = [] := rfl

theorem width_beq_of_sizeOK {n : Nat} (h : SizeOK n) :
    (((((n == 1) || (n == 2)) || (n == 4)) || (n == 8)) || (n == 16)) = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mem_read_error {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {s z : State}
    {e : Sail.Error exception} (hsz : SizeOK n)
    (h : Mem_read__2 va n a false false s = .error e z) :
    Mem_read va n a s = .error e z := by
  unfold Mem_read
  simp [ArmFull.assert, PreSail.assert, width_beq_of_sizeOK hsz, bind, EStateM.bind,
    Functor.map, EStateM.map, h, pure, EStateM.pure]

theorem mem_read1_error {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {s z : State}
    {e : Sail.Error exception} (hsz : SizeOK n)
    (h : Mem_read__2 va n a false false s = .error e z) :
    Mem_read__1 va n a false s = .error e z := by
  unfold Mem_read__1
  simp [ArmFull.assert, PreSail.assert, width_beq_of_sizeOK hsz, bind, EStateM.bind,
    Functor.map, EStateM.map, h, pure, EStateM.pure]

theorem mem_set_error {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {w : BitVec (n * 8)}
    {s z : State} {e : Sail.Error exception} (hsz : SizeOK n)
    (h : Mem_set__2 va n a false false w s = .error e z) :
    Mem_set va n a w s = .error e z := by
  unfold Mem_set
  simp [ArmFull.assert, PreSail.assert, width_beq_of_sizeOK hsz, bind, EStateM.bind,
    Functor.map, EStateM.map, h, pure, EStateM.pure]

theorem mem_set1_error {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {w : BitVec (n * 8)}
    {s z : State} {e : Sail.Error exception} (hsz : SizeOK n)
    (h : Mem_set__2 va n a false false w s = .error e z) :
    Mem_set__1 va n a false w s = .error e z := by
  unfold Mem_set__1
  simp [ArmFull.assert, PreSail.assert, width_beq_of_sizeOK hsz, bind, EStateM.bind,
    Functor.map, EStateM.map, h, pure, EStateM.pure]

theorem zero_abortCutV3 {s t : State} {w : Bool} {va : BitVec 64} {n : Nat} (hn : 0 < n)
    (pref : EventsPrefix s t)
    (h3 : dataVATraceV3 (eventDelta s t) = [])
    (hframe : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
      el0ReadByte? t q = some b → el0ReadByte? s q = some b) :
    MemAbortCut s t [(w, va, n)] 0 [] ∧
    MemFaultCutV3 s t [(w, va, n)] 0 [] ∧
    Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) := by
  have len := dataVATraceV3_length (eventDelta s t)
  rw [h3, List.length_nil] at len
  have h2 := List.length_eq_zero_iff.mp (show (dataVATraceV2 (eventDelta s t)).length = 0 by omega)
  have hns : Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) :=
    noSveDataEventsV2_trace.mpr (h3.trans h2.symm)
  have hlen : 0 < (accBytes [(w, va, n)]).length := by
    simp [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, hn]
  have hcut : MemFaultCut s t [(w, va, n)] 0 [] := by
    refine ⟨pref, Nat.zero_le _, ?_, ?_, ?_⟩
    · intro b; simp [runBytes, h2, traceBytes]
    · simp [writeVAs]
    · intro q hq b hb; exact hframe q hq b hb
  refine ⟨⟨hcut, hlen⟩, ⟨hcut, ?_⟩, hns⟩
  intro b; simp [runBytesV3, h3, traceBytes]

theorem CutCoupled.single_store_abortV3
    {H : Handler} {s f t g : State} {va : BitVec 64} {n : Nat} {a : AccessDescriptor}
    {w : BitVec (n * 8)} {op : State → Call Unit} {cont : Unit → Prog}
    (shape : op f = .mem (.write va n a w) ∨
      (∃ pair, op f = .mem (.writeP va n a pair w)) ∨
      ∃ pair hi, op f = .mem (.writePO va n a pair hi w))
    (flat : H (op f) f = .ok () g)
    (real : (op s).run s = .error (.User (.Error_ExceptionTaken ())) t)
    (cut : MemAbortCut s t [(true, va, n)] 0 []) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  refine CutCoupled.store_abort (i := 0) shape flat real ?_ (Nat.zero_le _)
  rw [byteWrites_zero]; exact cut

theorem CutCoupled.single_load_abortV3
    {H : Handler} {Wf : WriteFnR} {s f t g : State} {va : BitVec 64} {n : Nat}
    {a : AccessDescriptor} {v : BitVec (n * 8)}
    {op : State → Call (BitVec (n * 8))} {cont : BitVec (n * 8) → Prog}
    (shape : op f = .mem (.read va n a) ∨ ∃ pair, op f = .mem (.readP va n a pair))
    (flat : H (op f) f = .ok v g)
    (real : (op s).run s = .error (.User (.Error_ExceptionTaken ())) t)
    (cut : MemAbortCut s t [(false, va, n)] 0 []) :
    CutCoupled H plainAccsR Wf (.call op cont) s f := by
  refine CutCoupled.call_abort (i := 0) (wr := []) flat real ?_ (List.nil_prefix)
  rcases shape with h | ⟨_, h⟩ <;> rw [h] <;> exact cut

end IsaWitness.Std.Leak
