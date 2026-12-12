/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSpecialControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.WhileloProgram
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Whilelo.Fields
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Kit.SveAccess.Program
import all IsaWitness.Std.Kit.SimdLengthQuery.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Kit.EodCases.Defs

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdLength
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Whilelo
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

private theorem fromLength {p : Prog} (h : PublicControlProg (lengthSetup false p)) :
    PublicControlProg p := by
  unfold lengthSetup at h
  exact h.2.2.2.2.2.2

private theorem fromAccess {p : Prog} (h : PublicControlProg (checkSVE p)) :
    PublicControlProg p := by
  have mode : PublicControlProg (checkVectorMode false p) := h.2.2.2.2
  have el2 : PublicControlProg (checkVectorEL2 false p) := mode.2.2.2.2.2.2
  have el3 : PublicControlProg (checkVectorEL3 false p) := el2.2.2
  exact el3.2.2.2.2

private theorem fromBody (x : Fields) (b : Bool) (h : PublicControlProg (body b x)) :
    (∀ r t, UserContentRegsEq r t → operand (rsize x) x.rn r = operand (rsize x) x.rn t) ∧
    ∀ r t, UserContentRegsEq r t → operand (rsize x) x.rm r = operand (rsize x) x.rm t := by
  unfold body withVL at h
  have len := fromLength h.2.2
  have g := len.2 128
  have e := g.2.1
  have a : PublicControlProg (checkSVE (finish (destination x) 128 (width x) (rsize x) x.rn x.rm)) := by
    cases b
    · exact e
    · exact e.2.2
  have ops := fromAccess a
  exact ⟨ops.1,(ops.2 0).1⟩

private theorem distinct (r : Regs) :
    ∃ s t : Regs, UserContentRegsEq s t ∧ operand 64 0 s ≠ operand 64 0 t := by
  let s := {r with gpr := r.gpr.set 0 0#64}
  let t := {r with gpr := r.gpr.set 0 1#64}
  refine ⟨s,t,?_,?_⟩
  · have eq : userContentOf s t = userContentOf t t := rfl
    exact (eq.trans (userContentOf_self t)).symm
  · simp [s,t,operand]

/-- The structural public-control test requires even a data-only peek to
be public. The WHILELO example reads X0 as its limit. This refutes the
structural test alone and makes no claim about observable leakage. -/
public theorem whilelo_operand_obstruction {e : Entry whileloKey}
    (hit : lookup inventory whileloKey = some e) (r : Regs) :
    ∃ x, e.program.encode x = 0x25e01fe0#32 ∧
      ∀ c ∈ e.program.cases, ∀ (real : Type) [SailReal real], ¬ PublicControlProg (c.prog real x) := by
  have eq : e = ⟨whilelo,whileloProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_whilelo (base := fun _ => none) (R := Empty) bundle))
  subst e
  let x : Fields := ⟨3,0,1,31,0⟩
  refine ⟨x,by change encode x = _; decide +kernel,?_⟩
  intro c hc real _ h
  obtain ⟨s,t,agree,diff⟩ := distinct r
  change c ∈ EodCases.cases body whilelo.seeIndex [] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact diff ((fromBody x false h.2).2 s t agree)
  · obtain rfl := List.mem_singleton.mp tail
    exact diff ((fromBody x true h.2).2 s t agree)

/-- For this structural test, equality of the two data operands is also
sufficient. The subsequent flags and predicate writes need no further
public-data hypothesis. -/
public theorem whilelo_control_iff (x : Fields) (b : Bool) :
    PublicControlProg (body b x) ↔
    (∀ r t, UserContentRegsEq r t → operand (rsize x) x.rn r = operand (rsize x) x.rn t) ∧
    (∀ r t, UserContentRegsEq r t → operand (rsize x) x.rm r = operand (rsize x) x.rm t) := by
  refine ⟨fromBody x b,?_⟩
  rintro ⟨left,right⟩
  unfold body
  apply gatePublic
  intro vl
  unfold finish
  refine ⟨left,fun _ => ⟨right,fun _ => ?_⟩⟩
  apply chooseBits_public
  intro _
  refine ⟨fun _ _ _ => rfl,?_⟩
  unfold commit
  apply PublicControlProg.setRegs_footprint _ (writePPublic _ _)
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

end IsaWitness.Std.RegistryV2.Sve
