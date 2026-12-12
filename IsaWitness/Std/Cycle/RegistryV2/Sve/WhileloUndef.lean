/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Write.Store
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueUndef
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.SimdControlFacts

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Whilelo
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section

private theorem whileloFinishSafe (x : Fields) (vl : Nat) :
    ProgUndefSafe (finish (destination x) vl (width x) (rsize x) x.rn x.rm) := by
  unfold finish
  intro lhs rhs
  exact ⟨trivial,fun _ => writePUndefSafe _ _⟩

theorem whileloCasesUndefSafe (c : Case Fields) (hc : c ∈ whileloProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : ProgUndefSafe (c.prog real x) := by
  have safe (bti : Bool) : ProgUndefSafe (BtiStep.decodePrefix whilelo.seeIndex [] (body bti x)) :=
    gateUndefSafe bti (whileloFinishSafe x)
  change c ∈ EodCases.cases body whilelo.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

theorem whileloLookupUndefSafe {e : Entry whileloKey} (hit : lookup inventory whileloKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : ProgUndefSafe (c.prog real x) := by
  have eq : e = ⟨whilelo,whileloProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_whilelo (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact whileloCasesUndefSafe c hc real x

theorem whileloUndefSat :
    ∃ e, lookup inventory whileloKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x25200c00#32 ∧
        ∀ (real : Type) [SailReal real], ProgUndefSafe (c.prog real x) := by
  have hit : lookup inventory whileloKey = some (⟨whilelo,whileloProgram⟩ : Entry whileloKey) :=
    lookup_whilelo (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨0,0,0,0,0⟩,rfl,?_⟩
  exact fun real _ => whileloLookupUndefSafe hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
