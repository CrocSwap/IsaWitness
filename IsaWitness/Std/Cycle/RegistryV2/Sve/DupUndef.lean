/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdControlFacts

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.Sve.Dup
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section

private theorem writeSafe {vl : Nat} (zd : Fin 32) (v : BitVec vl) :
    ProgUndefSafe (Forms.Sve.Write.writeZ zd v) := by
  have h : ProgUndefSafe (SimdReg.store zd (fun _ => v) vl) := ⟨trivial, fun _ => trivial⟩
  exact safeControl.test (SimdControlFacts.lengthSetup safeControl true h)
    (SimdControlFacts.lengthSetup safeControl false h)

private theorem dupFinishSafe (x : Fields) (vl : Nat) :
    ProgUndefSafe (finish (destination x) vl (width x) x.rn) := by
  exact fun _ => ⟨trivial, fun _ => writeSafe _ _⟩

theorem dupCasesUndefSafe (c : Case Fields) (hc : c ∈ dupProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : ProgUndefSafe (c.prog real x) := by
  have safe (bti : Bool) : ProgUndefSafe (BtiStep.decodePrefix dup.seeIndex [] (body bti x)) := by
    let next := fun vl => Forms.Sve.gate bti (EodCases.eodW bti
      (checkSVE (finish (destination x) vl (width x) x.rn)))
    have h : ProgUndefSafe (.peek (fun r => (SimdLength.lengthAt r).toNat) next) :=
      fun vl => safeControl.test (test := fun s => Forms.Sve.enabled s.regs)
        (safeEod bti (checkSVE_closed safeControl safeTrap (fun _ _ => trivial)
          trivial (dupFinishSafe x vl))) (safeEod bti (p := Forms.Sve.undefinedBody) trivial)
    exact safeControl.test (test := fun s => streaming s.regs)
      (SimdControlFacts.lengthSetup safeControl true h) (SimdControlFacts.lengthSetup safeControl false h)
  change c ∈ EodCases.cases body dup.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

theorem dupLookupUndefSafe {e : Entry dupKey} (hit : lookup inventory dupKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : ProgUndefSafe (c.prog real x) := by
  have eq : e = ⟨dup,dupProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_dup (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact dupCasesUndefSafe c hc real x

theorem dupUndefSat :
    ∃ e, lookup inventory dupKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x05203800#32 ∧
        ∀ (real : Type) [SailReal real], ProgUndefSafe (c.prog real x) := by
  have hit : lookup inventory dupKey = some (⟨dup,dupProgram⟩ : Entry dupKey) :=
    lookup_dup (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨0,0,0⟩,rfl,?_⟩
  exact fun real _ => dupLookupUndefSafe hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
