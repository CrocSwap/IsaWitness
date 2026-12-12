/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SplitStoreCutSat
public import IsaWitness.Std.Cycle.Proof.OrderedCutImage
import all IsaWitness.Std.UserView.ProjStep.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000

@[expose] public section

def writeImage (s : State) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : State :=
  { s with mem := (List.range n).foldl (fun m i =>
    m.insert (va + BitVec.ofNat 64 i).toNat (v.extractLsb' (8 * i) 8)) s.mem }

noncomputable def pairHandler : Handler
  | _, .mem (.writeP va n _ _ v), s => .ok () (writeImage s va n v)
  | _, c, s => c.run s

def pairProg (a : AccessDescriptor) (v : BitVec 128) : Prog :=
  .call (fun _ => .mem (.writeP 0xff8#64 16 a true v)) (fun _ => .done)

theorem pair_replays : CallReplays pairHandler plainWritesR [.writeP] := by
  intro α c hc s v t hr q
  cases c with
  | mem m =>
    cases m <;> simp [Call.kind, Mem.Call.kind] at hc
    case writeP va n a p w =>
      change EStateM.Result.ok () (writeImage s va n w) = _ at hr
      cases hr
      exact replayWrites_store s va n w q
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hc
  | sys op => cases op <;> simp [Call.kind] at hc
  | userSys op => cases op <;> simp [Call.kind] at hc
  | _ => simp [Call.kind] at hc

theorem pair_coupled (v : BitVec 128) (f : State) :
    ∃ (s z : State) (a : AccessDescriptor),
      CutCoupled pairHandler plainAccsR plainWritesR (pairProg a v) s f ∧
      Prog.runWith (fun c => c.run) (pairProg a v) s = .error (.User (.Error_ExceptionTaken ())) z ∧
      Prog.runWith pairHandler (pairProg a v) f = .ok () (writeImage f 0xff8 16 v) ∧
      MemAbortCut s z [(true, 0xff8#64, 16)] 8 (byteWrites 0xff8#64 v 8) := by
  obtain ⟨s, z, a, ab, cut⟩ := split_cut_sat v
  refine ⟨s, z, a, ?_, ?_, rfl, cut⟩
  · exact CutCoupled.store_abort (va := 0xff8#64) (n := 16) (a := a) (w := v)
      (i := 8) (g := writeImage f 0xff8 16 v) (t := z) (.inr (.inl ⟨true, rfl⟩)) rfl ab cut (by decide)
  · have hab : (Call.mem (.writeP 0xff8#64 16 a true v)).run s =
        .error (.User (.Error_ExceptionTaken ())) z := ab
    simp only [pairProg, Prog.runWith, hab]

end

end IsaWitness.Chip.GB10.SplitStore

