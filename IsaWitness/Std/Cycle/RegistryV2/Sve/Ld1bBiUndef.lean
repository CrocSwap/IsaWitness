/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Std.Cycle.RegistryV2.Sve.ByteLoadUndef
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Load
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
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Forms.Sve.Ld1bBi
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section


private theorem ld1bBiFinishSafe (x : Fields) (vl : Nat) :
    ProgUndefSafe (finish x vl) := by
  refine ⟨trivial,?_⟩
  intro b
  apply lengthUndefSafe
  intro mask
  refine ⟨trivial,fun init => ⟨trivial,fun data => ?_⟩⟩
  unfold access Mem.accSVEProgV2
  refine ⟨(fun _ _ => ⟨_,rfl⟩),fun seed d => ?_⟩
  apply selectBaseUndefSafe
  · exact byteLoadUndefSafe _ _ _ _ _ _ _
  · exact fun _ => byteLoadUndefSafe _ _ _ _ _ _ _

theorem ld1bBiCasesUndefSafe (c : Case Fields) (hc : c ∈ ld1bBiProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : ProgUndefSafe (c.prog real x) := by
  have safe (bti : Bool) : ProgUndefSafe (BtiStep.decodePrefix ld1bBi.seeIndex [] (body bti x)) :=
    gateUndefSafe bti (ld1bBiFinishSafe x)
  change c ∈ EodCases.cases body ld1bBi.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

theorem ld1bBiLookupUndefSafe {e : Entry ld1bBiKey} (hit : lookup inventory ld1bBiKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : ProgUndefSafe (c.prog real x) := by
  have eq : e = ⟨ld1bBi,ld1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBi (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact ld1bBiCasesUndefSafe c hc real x

theorem ld1bBiUndefSat :
    ∃ e, lookup inventory ld1bBiKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0xa400a000#32 ∧
        ∀ (real : Type) [SailReal real], ProgUndefSafe (c.prog real x) := by
  have hit : lookup inventory ld1bBiKey = some (⟨ld1bBi,ld1bBiProgram⟩ : Entry ld1bBiKey) :=
    lookup_ld1bBi (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨0,0,0,0⟩,rfl,?_⟩
  exact fun real _ => ld1bBiLookupUndefSafe hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
