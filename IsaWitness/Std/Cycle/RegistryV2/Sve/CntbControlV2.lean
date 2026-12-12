/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveControlV2
import all IsaWitness.Std.Kit.SveAccess.Reads
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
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

private theorem resultPublicV2 (rd : BitVec 5) (v : Regs → BitVec 64) :
    PublicControlProgV2 (GprResult.prog [1743] rd v) := by
  refine ⟨?_, trivial⟩
  intro a b h
  refine ⟨frames_userContent_preserves (GprResult.frames rd v) (GprResult.frames rd v)
    (gprResult_footprint_userContent rd) h.1,?_⟩
  unfold Forms.AddSubShift.writeX64
  split <;> exact h.2

private theorem cntbDecodedPublicV2 (bti : Bool) (x : Fields) :
    PublicControlProgV2 (BtiStep.decodePrefix cntb.seeIndex [] (body bti x)) := by
  have finishPub : PublicControlProgV2 (finish x.imm4 x.pattern x.rd) :=
    SvePublicV2.lengthPublic (resultPublicV2 _ _)
  refine ⟨fun _ _ h => ⟨userContentRegsEq_SEE_set _ h.1,h.2⟩,?_⟩
  change PublicControlProgV2 (body bti x)
  unfold body available
  exact SvePublicV2.testAccess_public (by simd_reads fun _ h => h)
    (SvePublicV2.eod bti (SvePublicV2.checkSVE_public finishPub))
    (SvePublicV2.eod bti (p := undef) trivial)

theorem cntbCasesPublicV2 (c : Case Fields) (hc : c ∈ cntbProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : PublicControlProgV2 (c.prog real x) := by
  change c ∈ EodCases.cases body cntb.seeIndex [] at hc
  rcases List.mem_cons.1 hc with rfl | tail
  · exact cntbDecodedPublicV2 false x
  · obtain rfl := List.mem_singleton.mp tail
    exact cntbDecodedPublicV2 true x

theorem cntbLookupPublicV2 {e : Entry cntbKey} (hit : lookup inventory cntbKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : PublicControlProgV2 (c.prog real x) := by
  have eq : e = ⟨cntb,cntbProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_cntb (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact cntbCasesPublicV2 c hc real x

theorem cntbControlSatV2 :
    ∃ e, lookup inventory cntbKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x0420e3e0#32 ∧
        ∀ (real : Type) [SailReal real], PublicControlProgV2 (c.prog real x) := by
  have hit : lookup inventory cntbKey = some (⟨cntb,cntbProgram⟩ : Entry cntbKey) :=
    lookup_cntb (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨0,31,0⟩,rfl,?_⟩
  exact fun real _ => cntbLookupPublicV2 hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
