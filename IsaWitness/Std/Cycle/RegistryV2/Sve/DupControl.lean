/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem rightBranch {f : State → Bool} {p q : Prog}
    (h : PublicControlProg (.test f p q)) : PublicControlProg q := h.2.2

private theorem leftBranch {f : State → Bool} {p q : Prog}
    (h : PublicControlProg (.test f p q)) : PublicControlProg p := h.2.1

private theorem throughCheck {p : Prog} (h : PublicControlProg (checkSVE p)) :
    PublicControlProg p := by
  have mode : PublicControlProg (checkVectorMode true p) := leftBranch h
  have rest : PublicControlProg (checkVectorEL2 true p) :=
    rightBranch (rightBranch (rightBranch mode))
  have el3 : PublicControlProg (checkVectorEL3 true p) := rightBranch rest
  exact rightBranch (rightBranch el3)

private theorem throughVL {k : Nat → Prog} (h : PublicControlProg (Forms.Sve.withVL k)) :
    PublicControlProg (k 128) := by
  have setup : PublicControlProg (SimdLength.lengthSetup true
    (.peek (fun r => (SimdLength.lengthAt r).toNat) k)) := leftBranch h
  have read : PublicControlProg (.peek (fun r => (SimdLength.lengthAt r).toNat) k) :=
    rightBranch (rightBranch (rightBranch setup))
  exact read.2 128

private theorem differentSP (r : Regs) :
    UserContentRegsEq { r with SP_EL0 := 0 } { r with SP_EL0 := 1 } := by
  exact congrArg (fun a : Regs => { a with SP_EL0 := 1 }) (show r = userContentOf r r from
    UserContentRegsEq.refl r)

/-- The structural criterion requires the data operand itself to agree. -/
theorem dupOperandAgreement (x : Fields) (h : PublicControlProg (body false x)) :
    ∀ a b, UserContentRegsEq a b → operand x.rn a = operand x.rn b := by
  have hf : PublicControlProg (finish (destination x) 128 (width x) x.rn) :=
    throughCheck (leftBranch (throughVL h))
  exact hf.1

/-- DUP Z0.B, WSP distinguishes two user stacks at the data peek. This refutes
the structural sufficient condition only, without claiming a trace difference. -/
theorem dupLookupControlObstruction :
    ∃ e, lookup inventory dupKey = some e ∧
      ∃ c ∈ e.program.cases, ∃ x, e.program.encode x = 0x05203be0#32 ∧
        ∀ (real : Type) [SailReal real], ¬ PublicControlProg (c.prog real x) := by
  have hit : lookup inventory dupKey = some (⟨dup,dupProgram⟩ : Entry dupKey) :=
    lookup_dup (base := fun _ => none) (R := Empty) bundle
  let x : Fields := ⟨0,31,0⟩
  refine ⟨_,hit,_,List.mem_cons_self,x,by decide +kernel,?_⟩
  intro real _ h
  change PublicControlProg (BtiStep.decodePrefix dup.seeIndex [] (body false x)) at h
  have bad : 0#64 = 1#64 := dupOperandAgreement x h.2 _ _ (differentSP default)
  exact (by decide : (0#64) ≠ 1#64) bad

end
end IsaWitness.Std.RegistryV2.Sve
