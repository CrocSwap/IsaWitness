/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSveControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSveControl
import all IsaWitness.Std.Kit.SveAccess.Reads
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSpecialControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases


import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.SimdControlFacts

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.Sve.Cntb
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section

private theorem cntb_body_public (bti : Bool) (x : Fields) : PublicControlProg (body bti x) := by
  have finishPub : PublicControlProg (finish x.imm4 x.pattern x.rd) := by
    unfold finish
    exact testAccess_public (by simd_reads fun _ h => h)
      (lengthSetup_public true (gprResult_prog_publicControlProg _ _ _))
      (lengthSetup_public false (gprResult_prog_publicControlProg _ _ _))
  unfold body available
  exact testAccess_public (by simd_reads fun _ h => h)
    (eodW_publicControlProg _ _ (checkSVE_public finishPub))
    (eodW_publicControlProg _ _ PublicControlProg.raise)

theorem cntbCasesPublic (c : Case Fields) (hc : c ∈ cntbProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : PublicControlProg (c.prog real x) := by
  change c ∈ EodCases.cases body cntb.seeIndex [] at hc
  rcases List.mem_cons.1 hc with rfl | tail
  · exact decodePrefix_publicControlProg _ _ _ (cntb_body_public false x)
  · obtain rfl := List.mem_singleton.mp tail
    exact decodePrefix_publicControlProg _ _ _ (cntb_body_public true x)

theorem cntbLookupPublic {e : Entry cntbKey} (hit : lookup inventory cntbKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : PublicControlProg (c.prog real x) := by
  have eq : e = ⟨cntb,cntbProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_cntb (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact cntbCasesPublic c hc real x

theorem cntbControlSat :
    ∃ e, lookup inventory cntbKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x0420e3e0#32 ∧
        ∀ (real : Type) [SailReal real], PublicControlProg (c.prog real x) := by
  have hit : lookup inventory cntbKey = some (⟨cntb,cntbProgram⟩ : Entry cntbKey) :=
    lookup_cntb (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨0,31,0⟩,rfl,?_⟩
  exact fun real _ => cntbLookupPublic hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
