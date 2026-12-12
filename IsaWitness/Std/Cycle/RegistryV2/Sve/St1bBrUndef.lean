/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBiUndef
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.ByteLoadUndef
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueUndef
public import IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Forms.Sve.St1bBr
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section


private theorem st1bBrFinishSafe (x : Fields) (vl : Nat) : ProgUndefSafe (finish x vl) := by
  refine ⟨trivial,?_⟩
  intro b
  apply lengthUndefSafe
  intro mask
  refine ⟨trivial,fun off => ⟨trivial,fun init => ?_⟩⟩
  unfold access Mem.accSVEProgV2
  refine ⟨(fun _ _ => ⟨_,rfl⟩),fun seed d => ?_⟩
  apply selectBaseUndefSafe
  · exact byteStoreUndefSafe _ _ _ _ _ _
  · intro ptr v
    apply lengthUndefSafe
    intro src
    exact byteStoreUndefSafe _ _ _ _ _ _

theorem st1bBrCasesUndefSafe (c : Case Fields) (hc : c ∈ st1bBrProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : ProgUndefSafe (c.prog real x) := by
  have safe (bti : Bool) : ProgUndefSafe (BtiStep.decodePrefix st1bBr.seeIndex [] (body bti x)) :=
    by
      change ProgUndefSafe (body bti x)
      unfold body
      cases x.rm == 31#5 <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · exact gateUndefSafe bti (st1bBrFinishSafe x)
      · unfold withVL
        apply lengthUndefSafe
        intro _
        exact ⟨safeEod bti (p := undefinedBody) trivial,safeEod bti (p := undefinedBody) trivial⟩
  change c ∈ EodCases.cases body st1bBr.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

theorem st1bBrLookupUndefSafe {e : Entry st1bBrKey} (hit : lookup inventory st1bBrKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : ProgUndefSafe (c.prog real x) := by
  have eq : e = ⟨st1bBr,st1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBr (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact st1bBrCasesUndefSafe c hc real x

theorem st1bBrUndefSat :
    ∃ e, lookup inventory st1bBrKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0xe4004000#32 ∧
        ∀ (real : Type) [SailReal real], ProgUndefSafe (c.prog real x) := by
  have hit : lookup inventory st1bBrKey = some (⟨st1bBr,st1bBrProgram⟩ : Entry st1bBrKey) :=
    lookup_st1bBr (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨0,0,0,0,0⟩,rfl,?_⟩
  exact fun real _ => st1bBrLookupUndefSafe hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
