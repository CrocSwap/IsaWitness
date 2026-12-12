/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.SimdControlFacts

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.Sve.Cntb
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section

private theorem cntbFinishSafe (x : Fields) : ProgUndefSafe (finish x.imm4 x.pattern x.rd) := by
  have result : ProgUndefSafe (GprResult.prog [1743] x.rd (countValue x.imm4 x.pattern)) := trivial
  exact safeControl.test (SimdControlFacts.lengthSetup safeControl true result)
    (SimdControlFacts.lengthSetup safeControl false result)

theorem cntbCasesUndefSafe (c : Case Fields) (hc : c ∈ cntbProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : ProgUndefSafe (c.prog real x) := by
  have safe (bti : Bool) : ProgUndefSafe (BtiStep.decodePrefix cntb.seeIndex [] (body bti x)) :=
    safeControl.test (test := fun s => available s.regs)
      (safeEod bti (checkSVE_closed safeControl safeTrap (fun _ _ => trivial)
        trivial (cntbFinishSafe x))) (safeEod bti (p := undef) trivial)
  change c ∈ EodCases.cases body cntb.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

theorem cntbLookupUndefSafe {e : Entry cntbKey} (hit : lookup inventory cntbKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : ProgUndefSafe (c.prog real x) := by
  have eq : e = ⟨cntb,cntbProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_cntb (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact cntbCasesUndefSafe c hc real x

theorem cntbUndefSat :
    ∃ e, lookup inventory cntbKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x0420e3e0#32 ∧
        ∀ (real : Type) [SailReal real], ProgUndefSafe (c.prog real x) := by
  have hit : lookup inventory cntbKey = some (⟨cntb,cntbProgram⟩ : Entry cntbKey) :=
    lookup_cntb (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨0,31,0⟩,rfl,?_⟩
  exact fun real _ => cntbLookupUndefSafe hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
