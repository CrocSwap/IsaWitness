/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.FaultFrameSat
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutSingle
import all IsaWitness.Chip.GB10.S3OorWitness
public import IsaWitness.Std.Cycle.Proof.OrderedCutImage
import all IsaWitness.Std.UserView.ProjStep.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10.SingleStore
set_option autoImplicit false
set_option maxRecDepth 50000

open S3StoreCallsSat

private def writeImage (s : State) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : State :=
  { s with mem := (List.range n).foldl (fun m i =>
    m.insert (va + BitVec.ofNat 64 i).toNat (v.extractLsb' (8 * i) 8)) s.mem }

private noncomputable def handler : Handler
  | _, .mem (.write va n _ v), s => .ok () (writeImage s va n v)
  | _, c, s => c.run s

private def prog (va : BitVec 64) (a : AccessDescriptor) : Prog :=
  .call (fun _ => .mem (.write va 8 a 0x1234)) (fun _ => .done)

private theorem replays : CallReplays handler plainWritesR [.write] := by
  intro α c hc s v t hr q
  cases c with
  | mem m =>
    cases m <;> simp [Call.kind, Mem.Call.kind] at hc
    case write va n a w =>
      change EStateM.Result.ok () (writeImage s va n w) = _ at hr
      cases hr
      exact replayWrites_store s va n w q
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hc
  | sys op => cases op <;> simp [Call.kind] at hc
  | userSys op => cases op <;> simp [Call.kind] at hc
  | _ => simp [Call.kind] at hc

private theorem zero {L : List VByte} {n : Nat} (pos : 0 < L.length)
    (empty : ∀ b, b ∉ L.take n) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases L with
    | nil => cases pos
    | cons b bs => exact (empty b (by simp)).elim

private theorem image_of_abort (f : State) (old : BitVec 64 → BitVec 8)
    (s0 z : State) (va : BitVec 64) (a : AccessDescriptor)
    (err : (Mem.Call.write va 8 a 0x1234).run s0 = .error (.User (.Error_ExceptionTaken ())) z)
    (pref : EventsPrefix s0 z) (tr : dataVATraceV2 (eventDelta s0 z) = [])
    (frame : ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s0 q = some b) :
    let p := prog va a
    let g := writeImage f va 8 0x1234
    CutCoupled handler plainAccsR plainWritesR p s0 f ∧
    Prog.runWith (fun c => c.run) p s0 = .error (.User (.Error_ExceptionTaken ())) z ∧
    Prog.runWith handler p f = .ok () g ∧
    MemAbortCut s0 z [(true, va, 8)] 0 [] ∧ runBytes s0 z = [] ∧
    ∀ q : BitVec 64, q.toNat < 2 ^ 55 →
      (∀ b, el0ReadByte? s0 q = some b → old q = b) →
      ∀ b, el0ReadByte? z q = some b → old q = b := by
  let p := prog va a
  let g := writeImage f va 8 0x1234
  have cut : MemAbortCut s0 z [(true, va, 8)] 0 [] :=
    abortCut_zero (by rw [accBytes_single_length]; decide) ⟨pref, tr, frame⟩
  have coupled : CutCoupled handler plainAccsR plainWritesR p s0 f :=
    CutCoupled.store_abort (op := fun _ => .mem (.write va 8 a 0x1234)) (cont := fun _ => .done)
      (va := va) (n := 8) (a := a) (w := 0x1234) (i := 0) (g := g) (t := z)
      (.inl rfl) rfl err cut (by decide)
  have flat : Prog.runWith handler p f = .ok () g := rfl
  have real : Prog.runWith (fun c => c.run) p s0 = .error (.User (.Error_ExceptionTaken ())) z := by
    have e : (Call.mem (.write va 8 a 0x1234)).run s0 = .error (.User (.Error_ExceptionTaken ())) z := err
    simp only [p, prog, Prog.runWith, e]
  have calls : p.Calls [.write] := .call (fun _ => List.mem_singleton_self _) (fun _ => .done)
  have safe : p.DrawsSafe := fun _ => trivial
  have none : runBytes s0 z = [] := by simp [runBytes, tr, traceBytes]
  obtain ⟨n, _, _, bytes, image⟩ := coupled.abort_image replays calls (by decide) safe flat real old
  have pos : 0 < (accBytes (accLogR handler plainAccsR p f)).length := by
    change 0 < (accBytes [(true, va, 8)]).length
    rw [accBytes_single_length]
    decide
  have hn := zero (n := n) pos (fun b h => by have hb := (bytes b).mpr h; rw [none] at hb; cases hb)
  subst n
  refine ⟨coupled,real,flat,cut,none,?_⟩
  intro q hl ho b hb
  simpa using image q hl ho (by simp) b hb

/-- The real store aborts without touching a data byte. The flat image
contains the entire write, but the cut selects the old view everywhere. -/
public theorem single_store_image_sat (f : State) (old : BitVec 64 → BitVec 8) :
    ∃ (s z g : State) (a : AccessDescriptor) (H : Handler) (p : Prog),
      CallReplays H plainWritesR [.write] ∧
      p = .call (fun _ => .mem (.write 0x1000000000000#64 8 a 0x1234)) (fun _ => .done) ∧
      CutCoupled H plainAccsR plainWritesR p s f ∧
      Prog.runWith (fun c => c.run) p s = .error (.User (.Error_ExceptionTaken ())) z ∧
      Prog.runWith H p f = .ok () g ∧
      (∀ q, imageByte g q = replayWrites (imageByte f) (byteWrites 0x1000000000000#64 0x1234#64 8) q) ∧
      MemAbortCut s z [(true, 0x1000000000000#64, 8)] 0 [] ∧ runBytes s z = [] ∧
      ∀ q : BitVec 64, q.toNat < 2 ^ 55 →
        (∀ b, el0ReadByte? s q = some b → old q = b) →
        ∀ b, el0ReadByte? z q = some b → old q = b := by
  obtain ⟨z, err, pref, tr, frame⟩ := gb10_store_abort_frame
  let va := B + BitVec.ofNat 64 0
  let a := dacc .AccessType_GPR false
  let p := prog va a
  let g := writeImage f va 8 0x1234
  obtain ⟨cc,real,flat,cut,none,fr⟩ := image_of_abort f old s0 z va a err pref tr frame
  exact ⟨s0,z,g,a,handler,p,replays,rfl,cc,real,flat,replayWrites_store f va 8 0x1234,cut,none,fr⟩

end IsaWitness.Chip.GB10.SingleStore
