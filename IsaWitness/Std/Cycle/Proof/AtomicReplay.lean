/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.AtomicFlatReturn
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutFold
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Base.Draw
import all IsaWitness.Std.UserView.ProjStep.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

def atomicImage (s : State) (ws : List (BitVec 64 × BitVec 8)) : State :=
  { s with mem := ws.foldl (fun m w => m.insert w.1.toNat w.2) s.mem }

def atomicOperand (s : State) (va : BitVec 64) (k : Nat) : BitVec k :=
  BitVec.ofNat k (FlatLE.leVal (fun x => s.mem.getD x 0) va.toNat (k / 8))

noncomputable def atomicHandler : Handler
  | _, .mem (@Mem.Call.atomic k va cmp op a), s =>
    let old := atomicOperand s va k
    .ok old (atomicImage s (atomicWritesR s.regs (.mem (.atomic va cmp op a)) old))
  | _, c, s => c.run s

theorem atomic_replays : CallReplays atomicHandler atomicWritesR [.atomic] := by
  intro α c hc s v t hr q
  cases c with
  | mem m =>
    cases m <;> simp [Call.kind, Mem.Call.kind] at hc
    case atomic k va cmp op a =>
      change EStateM.Result.ok (atomicOperand s va k)
        (atomicImage s (atomicWritesR s.regs (.mem (.atomic va cmp op a)) (atomicOperand s va k))) = _ at hr
      cases hr
      exact replayWrites_fold s.mem (atomicWritesR s.regs (.mem (.atomic va cmp op a)) (atomicOperand s va k)) q
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hc
  | sys op => cases op <;> simp [Call.kind] at hc
  | userSys op => cases op <;> simp [Call.kind] at hc
  | _ => simp [Call.kind] at hc


end
end IsaWitness.Std.Leak

