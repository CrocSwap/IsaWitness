/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem lengthPublic {p : Prog} (hp : PublicControlProg p) :
    PublicControlProg (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  testAccess_public (by simd_reads fun _ h => h)
    (lengthSetup_public true hp) (lengthSetup_public false hp)

theorem vlPublic {a b : Regs} (same : UserContentRegsEq a b) :
    SimdLength.lengthAt a = SimdLength.lengthAt b := by
  apply SimdReg.lengthAt_reads (ls := accessReads ++ SimdReg.lengthReads)
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact accessRegs_agree same l h
  simp only [SimdReg.lengthReads,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    rw [same] <;>
    simp (config := {decide := true}) only [Loc.copy,userContentOf,Register.TPIDR_EL0,
      Register.TPIDR2_EL0,Register.SPSR_EL1,Register.SPSR_EL2,Regs.ref_BitVec_64,regmap_set_self]
  all_goals first | rfl | congr 1 <;> apply regmap_set_self

theorem gatePublic (bti : Bool) {k : Nat → Prog} (h : ∀ vl, PublicControlProg (k vl)) :
    PublicControlProg (withVL fun vl => gate bti (EodCases.eodW bti (checkSVE (k vl)))) := by
  unfold withVL
  apply lengthPublic
  refine ⟨fun _ _ same => congrArg Int.toNat (vlPublic same),?_⟩
  intro vl
  unfold gate enabled
  exact testAccess_public (by simd_reads fun _ h => h)
    (eodW_publicControlProg _ _ (checkSVE_public (h vl)))
    (eodW_publicControlProg _ _ PublicControlProg.raise)

theorem writePPublic {n : Nat} (i : Fin 16) (v : BitVec n) : PublicControlProg (Write.writeP i v) := by
  apply lengthPublic
  unfold Write.storeP
  apply chooseBool_public
  intro _
  apply PublicControlProg.setRegs_footprint _ PublicControlProg.done
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

private theorem ptrueFinishPublic (x : Fields) (vl : Nat) :
    PublicControlProg (finish (destination x) vl (width x) x.pattern) := by
  unfold finish
  apply lengthPublic
  apply PublicControlProg.bump
  unfold generate
  exact chooseBits_public fun _ => writePPublic _ _

theorem ptrueCasesPublic (c : Case Fields) (hc : c ∈ ptrueProgram.cases)
    (real : Type) [SailReal real] (x : Fields) : PublicControlProg (c.prog real x) := by
  have safe (bti : Bool) : PublicControlProg (body bti x) :=
    gatePublic bti (ptrueFinishPublic x)
  change c ∈ EodCases.cases body ptrue.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact decodePrefix_publicControlProg _ _ _ (safe false)
  · obtain rfl := List.mem_singleton.mp tail
    exact decodePrefix_publicControlProg _ _ _ (safe true)

theorem ptrueLookupPublic {e : Entry ptrueKey} (hit : lookup inventory ptrueKey = some e)
    (c : Case e.program.Fields) (hc : c ∈ e.program.cases)
    (real : Type) [SailReal real] (x : e.program.Fields) : PublicControlProg (c.prog real x) := by
  have eq : e = ⟨ptrue,ptrueProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ptrue (base := fun _ => none) (R := Empty) bundle))
  subst e
  exact ptrueCasesPublic c hc real x

theorem ptrueControlSat :
    ∃ e, lookup inventory ptrueKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x25d8e3e0#32 ∧
        ∀ (real : Type) [SailReal real], PublicControlProg (c.prog real x) := by
  have hit : lookup inventory ptrueKey = some (⟨ptrue,ptrueProgram⟩ : Entry ptrueKey) :=
    lookup_ptrue (base := fun _ => none) (R := Empty) bundle
  refine ⟨_,hit,_,List.mem_cons_self,show Fields from ⟨3,31,0⟩,rfl,?_⟩
  exact fun real _ => ptrueLookupPublic hit _ List.mem_cons_self real _

end
end IsaWitness.Std.RegistryV2.Sve
