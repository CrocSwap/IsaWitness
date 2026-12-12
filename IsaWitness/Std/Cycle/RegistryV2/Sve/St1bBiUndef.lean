/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.ByteLoadUndef
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueUndef
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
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
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Forms.Sve.St1bBi
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section


theorem byteStoreUndefSafe {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    ProgUndefSafe (Bytes.store mask src w lanes addr acc) := by
  have all (n i : Nat) : ProgUndefSafe (walk (storeStep mask src w addr acc) (fun _ => .done) n i ()) := by
    induction n generalizing i with
    | zero => rw [walk]; trivial
    | succ n ih =>
      rw [walk,storeStep]
      split
      · exact fun _ => ih _
      · exact ih _
  exact all lanes 0

private theorem st1bBiFinishSafe (x : Fields) (vl : Nat) : ProgUndefSafe (finish x vl) := by
  refine ⟨trivial,?_⟩
  intro b
  apply lengthUndefSafe
  intro mask
  refine ⟨trivial,fun init => ?_⟩
  unfold access Mem.accSVEProgV2
  refine ⟨(fun _ _ => ⟨_,rfl⟩),fun seed d => ?_⟩
  apply selectBaseUndefSafe
  · exact byteStoreUndefSafe _ _ _ _ _ _
  · intro ptr
    apply lengthUndefSafe
    intro src
    exact byteStoreUndefSafe _ _ _ _ _ _

theorem st1bBiCasesUndefSafe (c : Case Fields) (hc : c ∈ st1bBiProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : ProgUndefSafe (c.prog real x) := by
  have safe (bti : Bool) : ProgUndefSafe (BtiStep.decodePrefix st1bBi.seeIndex [] (body bti x)) :=
    gateUndefSafe bti (st1bBiFinishSafe x)
  change c ∈ EodCases.cases body st1bBi.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

theorem st1bBiLookupUndefSafe {e : Entry st1bBiKey} (hit : lookup inventory st1bBiKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : ProgUndefSafe (c.prog real x) := by
  have eq : e = ⟨st1bBi,st1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBi (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact st1bBiCasesUndefSafe c hc real x

theorem st1bBiUndefSat :
    ∃ e, lookup inventory st1bBiKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0xe400e000#32 ∧
        ∀ (real : Type) [SailReal real], ProgUndefSafe (c.prog real x) := by
  have hit : lookup inventory st1bBiKey = some (⟨st1bBi,st1bBiProgram⟩ : Entry st1bBiKey) :=
    lookup_st1bBi (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨0,0,0,0,0⟩,rfl,?_⟩
  exact fun real _ => st1bBiLookupUndefSafe hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
