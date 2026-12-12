/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultCases
public import IsaWitness.Std.Kit.SimdControlFacts
public import IsaWitness.Std.Kit.VectorResult
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] def FaultOrder (p : Prog) : Prop :=
  ErrorOrder p ∧ ∀ G, p.CallArgs @FaultArg G

namespace FaultOrder
theorem done : FaultOrder .done := ⟨trivial, fun _ => trivial⟩
theorem fail {e : State → exception} : FaultOrder (.raise e) := ⟨trivial, fun _ => trivial⟩
theorem choice {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (h : ∀ v, FaultOrder (k v)) : FaultOrder (.choose site u k) :=
  ⟨fun v => (h v).1, fun _ v => (h v).2 _⟩
theorem call {α : Type} {c : State → Call α} {k : α → Prog}
    (nt : ∀ s, ¬ PartTakenTerm (c s)) (fa : ∀ s, FaultArg s (c s))
    (h : ∀ v, FaultOrder (k v)) : FaultOrder (.call c k) :=
  ⟨Or.inl ⟨nt, fun v => (h v).1⟩, fun _ => And.intro (fun s _ => fa s) (fun v => (h v).2 _)⟩
theorem write {g fp fr} : FaultOrder (.setRegs g fp fr .done) :=
  ⟨Or.inr ⟨Prog.Calls.done, Prog.Raises.done⟩, fun _ => trivial⟩
theorem closed : ControlClosed FaultOrder where
  test h g := ⟨And.intro h.1 g.1, fun _ => And.intro (h.2 _) (g.2 _)⟩
  bump h := ⟨h.1, fun _ => h.2 _⟩

-- CORE: the direct streaming trap always passes the current PC and offset zero,
-- even after the three draws constructing its exception record.
theorem streaming : FaultOrder SimdAccess.streamingTrap :=
  SimdControlFacts.streamingTrap closed (fun _ => choice fun _ => choice fun _ => choice fun _ =>
    call (fun _ h => h) (fun _ => And.intro rfl rfl) (fun _ => done))

theorem fpen {p : Prog} (h : FaultOrder p) : FaultOrder (SimdAccess.checkFpen p) :=
  SimdControlFacts.checkFpen closed h (fun _ => call (fun _ h => h) (fun _ => trivial) (fun _ => done)) fail

theorem adv {p : Prog} (h : FaultOrder p) : FaultOrder (SimdAccess.checkAdvSimd p) :=
  fpen (SimdControlFacts.checkStreaming closed h streaming)

theorem writeV {n : Nat} (i : Fin 32) (value : Regs → BitVec n) : FaultOrder (SimdReg.writeV i value) :=
  closed.test (lengthSetup closed true (askEnabled closed fun _ => choice fun _ => write))
    (lengthSetup closed false (askEnabled closed fun _ => choice fun _ => write))

theorem vector {n : Nat} (sites : List Nat) (i : Fin 32) (value : Regs → BitVec n) :
    FaultOrder (VectorResult.prog sites i value) := adv (closed.bumps sites (writeV i value))

theorem decode {p : Prog} (see : Int) (ks : List Nat) (h : FaultOrder p) :
    FaultOrder (BtiStep.decodePrefix see ks p) :=
  ⟨Or.inl ⟨rfl, (closed.bumps ks h).1⟩, fun _ => (closed.bumps ks h).2 _⟩

-- CORE: the BTI-enabled case runs the same body after its optional fault call.
theorem cases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ x, FaultOrder (E.prog x)) : ∀ cs ∈ BtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h x)
  · exact decode see ks (closed.test (call (fun _ h => h) (fun _ => trivial) (fun _ => h x)) (h x))

end FaultOrder
end
end IsaWitness.Std.Cycle.Proof

