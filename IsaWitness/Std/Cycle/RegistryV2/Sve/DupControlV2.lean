/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveControlV2
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueControl
import all IsaWitness.Std.Cycle.RegistryV2.Sve.DupControl
import all IsaWitness.Std.Kit.SveAccess.Reads
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdControlFacts

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.Sve.Dup
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section

open IsaWitness.Std.Forms.Sve

private theorem writeZPublicV2 {vl : Nat} (i : Fin 32) (v : BitVec vl) :
    PublicControlProgV2 (Write.writeZ i v) := by
  apply SvePublicV2.lengthPublic
  unfold SimdReg.store SimdReg.storeWith
  refine ⟨(chooseBool_public (site := 514) (k := fun _ => .done) (fun _ => trivial)).1,
    fun z => ⟨?_, trivial⟩⟩
  intro a b h
  exact ⟨frames_userContent_preserves (SimdReg.updateZ_frames i _) (SimdReg.updateZ_frames i _)
    (fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact isUserContentFootprintLoc_z i) h.1,h.2⟩

private theorem finishPublicV2 (x : Fields) (sp : x.rn = 31#5) (vl : Nat) :
    PublicControlProgV2 (finish (destination x) vl (width x) x.rn) := by
  unfold finish
  rw [sp]
  exact ⟨fun _ _ h => h.2,fun _ => SvePublicV2.chooseBits_public fun _ => writeZPublicV2 _ _⟩

theorem dupSPCasesPublicV2 (c : Case Fields) (hc : c ∈ dupProgram.cases)
    (real : Type) [SailReal real] (x : Fields) (sp : x.rn = 31#5) :
    PublicControlProgV2 (c.prog real x) := by
  have safe (bti : Bool) : PublicControlProgV2 (BtiStep.decodePrefix dup.seeIndex [] (body bti x)) := by
    refine ⟨fun _ _ h => ⟨userContentRegsEq_SEE_set _ h.1,h.2⟩,?_⟩
    change PublicControlProgV2 (body bti x)
    unfold body withVL
    apply SvePublicV2.lengthPublic
    refine ⟨fun _ _ h => congrArg Int.toNat (vlPublic h.1),?_⟩
    intro vl
    unfold gate enabled
    exact SvePublicV2.testAccess_public (by simd_reads fun _ h => h)
      (SvePublicV2.eod bti (SvePublicV2.checkSVE_public (finishPublicV2 x sp vl)))
      (SvePublicV2.eod bti (p := undefinedBody) trivial)
  change c ∈ EodCases.cases body dup.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact safe false
  · obtain rfl := List.mem_singleton.mp tail
    exact safe true

/-- Same selected WSP program, with SP_EL0 public in V2 and private in V1. -/
theorem dupWspControlComparison :
    ∃ e, lookup inventory dupKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x05203be0#32 ∧
        ∀ (real : Type) [SailReal real],
          PublicControlProgV2 (c.prog real x) ∧ ¬ PublicControlProg (c.prog real x) := by
  have hit : lookup inventory dupKey = some (⟨dup,dupProgram⟩ : Entry dupKey) :=
    lookup_dup (base := fun _ => none) (R := Empty) bundle
  let x : Fields := ⟨0,31,0⟩
  refine ⟨_,hit,_,List.mem_cons_self,x,by decide +kernel,?_⟩
  intro real _
  refine ⟨dupSPCasesPublicV2 _ List.mem_cons_self real x rfl,?_⟩
  intro h
  change PublicControlProg (BtiStep.decodePrefix dup.seeIndex [] (body false x)) at h
  have bad : 0#64 = 1#64 := dupOperandAgreement x h.2 _ _ (differentSP default)
  exact (by decide : (0#64) ≠ 1#64) bad

end
end IsaWitness.Std.RegistryV2.Sve
