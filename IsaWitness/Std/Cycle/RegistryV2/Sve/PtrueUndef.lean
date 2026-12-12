/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.SimdControlFacts

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ptrue
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section

theorem lengthUndefSafe {p : Prog} (hp : ProgUndefSafe p) :
    ProgUndefSafe (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  safeControl.test (SimdControlFacts.lengthSetup safeControl true hp)
    (SimdControlFacts.lengthSetup safeControl false hp)

theorem gateUndefSafe (bti : Bool) {k : Nat → Prog} (h : ∀ vl, ProgUndefSafe (k vl)) :
    ProgUndefSafe (withVL fun vl => gate bti (EodCases.eodW bti (checkSVE (k vl)))) := by
  unfold withVL
  apply lengthUndefSafe
  intro vl
  exact safeControl.test (test := fun s => enabled s.regs)
    (safeEod bti (checkSVE_closed safeControl safeTrap (fun _ _ => trivial)
      trivial (h vl))) (safeEod bti (p := undefinedBody) trivial)

theorem writePUndefSafe {n : Nat} (i : Fin 16) (v : BitVec n) : ProgUndefSafe (Write.writeP i v) := by
  apply lengthUndefSafe
  exact ⟨trivial,fun _ => trivial⟩

private theorem ptrueFinishSafe (x : Fields) (vl : Nat) :
    ProgUndefSafe (finish (destination x) vl (width x) x.pattern) := by
  unfold finish
  apply lengthUndefSafe
  exact ⟨trivial,fun _ => writePUndefSafe _ _⟩

theorem ptrueCasesUndefSafe (c : Case Fields) (hc : c ∈ ptrueProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : ProgUndefSafe (c.prog real x) := by
  have safe (bti : Bool) : ProgUndefSafe (BtiStep.decodePrefix ptrue.seeIndex [] (body bti x)) :=
    gateUndefSafe bti (ptrueFinishSafe x)
  change c ∈ EodCases.cases body ptrue.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

theorem ptrueLookupUndefSafe {e : Entry ptrueKey} (hit : lookup inventory ptrueKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : ProgUndefSafe (c.prog real x) := by
  have eq : e = ⟨ptrue,ptrueProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ptrue (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact ptrueCasesUndefSafe c hc real x

theorem ptrueUndefSat :
    ∃ e, lookup inventory ptrueKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x25d8e3e0#32 ∧
        ∀ (real : Type) [SailReal real], ProgUndefSafe (c.prog real x) := by
  have hit : lookup inventory ptrueKey = some (⟨ptrue,ptrueProgram⟩ : Entry ptrueKey) :=
    lookup_ptrue (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨3,31,0⟩,rfl,?_⟩
  exact fun real _ => ptrueLookupUndefSafe hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
