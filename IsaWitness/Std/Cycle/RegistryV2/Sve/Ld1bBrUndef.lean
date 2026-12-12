/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
public import IsaWitness.Std.Cycle.RegistryV2.Sve.ByteLoadUndef
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdControlFacts

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.Sve.Ld1bBr
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section


private theorem ld1bBrFinishSafe (x : Fields) (vl : Nat) :
    ProgUndefSafe (finish x vl) := by
  unfold finish
  refine ⟨trivial, fun b => ?_⟩
  apply lengthUndefSafe
  intro mask
  refine ⟨trivial, fun init => ⟨trivial, fun data => ⟨trivial, fun off => ?_⟩⟩⟩
  unfold access Mem.accSVEProgV2
  refine ⟨(fun _ _ => ⟨_,rfl⟩),fun _ d => ?_⟩
  apply selectBaseUndefSafe
  · exact byteLoadUndefSafe _ _ _ _ _ _ _
  · exact fun _ _ => byteLoadUndefSafe _ _ _ _ _ _ _

private theorem ld1bBrBodySafe (bti : Bool) (x : Fields) : ProgUndefSafe (body bti x) := by
  unfold body
  cases h : x.rm == 31#5
  · exact gateUndefSafe bti (ld1bBrFinishSafe x)
  · unfold Forms.Sve.withVL
    apply lengthUndefSafe
    intro vl
    exact safeControl.test (test := fun s => Forms.Sve.enabled s.regs)
      (safeEod bti (p := Forms.Sve.undefinedBody) trivial)
      (safeEod bti (p := Forms.Sve.undefinedBody) trivial)

theorem ld1bBrCasesUndefSafe (c : Case Fields) (hc : c ∈ ld1bBrProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : ProgUndefSafe (c.prog real x) := by
  have safe (bti : Bool) : ProgUndefSafe (BtiStep.decodePrefix ld1bBr.seeIndex [] (body bti x)) := by
    exact ld1bBrBodySafe bti x
  change c ∈ EodCases.cases body ld1bBr.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

theorem ld1bBrLookupUndefSafe {e : Entry ld1bBrKey} (hit : lookup inventory ld1bBrKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : ProgUndefSafe (c.prog real x) := by
  have eq : e = ⟨ld1bBr,ld1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBr (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact ld1bBrCasesUndefSafe c hc real x

theorem ld1bBrUndefSat :
    ∃ e, lookup inventory ld1bBrKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0xa4004000#32 ∧
        ∀ (real : Type) [SailReal real], ProgUndefSafe (c.prog real x) := by
  have hit : lookup inventory ld1bBrKey = some (⟨ld1bBr,ld1bBrProgram⟩ : Entry ld1bBrKey) :=
    lookup_ld1bBr (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨0,0,0,0⟩,rfl,?_⟩
  exact fun real _ => ld1bBrLookupUndefSafe hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
