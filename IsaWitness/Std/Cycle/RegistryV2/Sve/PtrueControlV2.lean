/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueControl
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveControlV2
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SveAccess.Reads
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSpecialControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak
import all IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSveControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSveControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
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

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ptrue
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section


theorem gatePublicV2 (bti : Bool) {k : Nat → Prog} (h : ∀ vl, PublicControlProgV2 (k vl)) :
    PublicControlProgV2 (withVL fun vl => gate bti (EodCases.eodW bti (checkSVE (k vl)))) := by
  unfold withVL
  apply SvePublicV2.lengthPublic
  refine ⟨fun _ _ h => congrArg Int.toNat (vlPublic h.1),?_⟩
  intro vl
  unfold gate enabled
  exact SvePublicV2.testAccess_public (by simd_reads fun _ h => h)
    (SvePublicV2.eod bti (SvePublicV2.checkSVE_public (h vl)))
    (SvePublicV2.eod bti (p := undefinedBody) trivial)

theorem writePPublicV2 {n : Nat} (i : Fin 16) (v : BitVec n) : PublicControlProgV2 (Write.writeP i v) := by
  apply SvePublicV2.lengthPublic
  unfold Write.storeP
  refine ⟨(chooseBool_public (site := 514) (k := fun _ => .done) (fun _ => trivial)).1,
    fun z => ⟨?_, trivial⟩⟩
  intro a b h
  exact ⟨frames_userContent_preserves (Write.updateP_frames i _) (Write.updateP_frames i _)
    (fun l hl => by obtain rfl := List.mem_singleton.mp hl; rfl) h.1,h.2⟩

private theorem ptrueFinishPublicV2 (x : Fields) (vl : Nat) :
    PublicControlProgV2 (finish (destination x) vl (width x) x.pattern) := by
  unfold finish
  apply SvePublicV2.lengthPublic
  unfold generate
  exact SvePublicV2.chooseBits_public (site := 5414) fun _ => writePPublicV2 _ _

theorem ptrueCasesPublicV2 (c : Case Fields) (hc : c ∈ ptrueProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : PublicControlProgV2 (c.prog real x) := by
  have safe (bti : Bool) : PublicControlProgV2 (body bti x) :=
    gatePublicV2 bti (ptrueFinishPublicV2 x)
  change c ∈ EodCases.cases body ptrue.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact ⟨fun _ _ h => ⟨userContentRegsEq_SEE_set _ h.1,h.2⟩,safe false⟩
  · obtain rfl := List.mem_singleton.mp tail
    exact ⟨fun _ _ h => ⟨userContentRegsEq_SEE_set _ h.1,h.2⟩,safe true⟩

theorem ptrueLookupPublicV2 {e : Entry ptrueKey} (hit : lookup inventory ptrueKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : PublicControlProgV2 (c.prog real x) := by
  have eq : e = ⟨ptrue,ptrueProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ptrue (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact ptrueCasesPublicV2 c hc real x

theorem ptrueControlSatV2 :
    ∃ e, lookup inventory ptrueKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x25d8e3e0#32 ∧
        ∀ (real : Type) [SailReal real], PublicControlProgV2 (c.prog real x) := by
  have hit : lookup inventory ptrueKey = some (⟨ptrue,ptrueProgram⟩ : Entry ptrueKey) :=
    lookup_ptrue (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨3,31,0⟩,rfl,?_⟩
  exact fun real _ => ptrueLookupPublicV2 hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
