/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
public import IsaWitness.Std.Forms.Bitfield.Core
public import IsaWitness.Std.Forms.Multiply.Core
public import IsaWitness.Std.Forms.Branch.BTI
public import IsaWitness.Std.Forms.System.Udf

public section
namespace IsaWitness.Std.Leak
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

theorem bitfield_publicControlProg (extend inzero : Bool) (x : Forms.MaskImmediate.Fields) :
    PublicControlProg (Forms.Bitfield.execProg extend inzero x) := by
  unfold Forms.Bitfield.execProg
  split
  · exact PublicControlProg.raise
  · split
    · exact PublicControlProg.raise
    · exact PublicControlProg.setRegs_footprint
        (gprResult_footprint_userContent x.Rd) PublicControlProg.done

theorem multiply_publicControlProg (op : Forms.Multiply.Operation) (x : Forms.Multiply.Operands) :
    PublicControlProg (Forms.Multiply.execProg op x) :=
  bumps_publicControlProg _ _
    (PublicControlProg.setRegs_footprint (gprResult_footprint_userContent x.Rd) PublicControlProg.done)

theorem eodW_publicControlProg (bti : Bool) (tail : Prog) (h : PublicControlProg tail) :
    PublicControlProg (EodCases.eodW bti tail) := by
  cases bti
  · exact h
  · exact PublicControlProg.test btiFault_eq_of_userContentRegsEq PublicControlProg.call h

theorem eodCases_publicControlProg {F : Type} (body : Bool → F → Prog) (see : Int)
    (ks : List Nat) (hbody : ∀ b x, PublicControlProg (body b x)) :
    ∀ c ∈ EodCases.cases body see ks, ∀ (real : Type) [SailReal real] (x : F),
      PublicControlProg (c.prog real x) := by
  intro c hc real _ x
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix_publicControlProg see ks _ (hbody false x)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix_publicControlProg see ks _ (hbody true x)
  cases hc

private theorem setBTypeNext_preserves (s1 s2 : State) (h : UserContentRegsEq s1.regs s2.regs) :
    UserContentRegsEq (Register.BTypeNext.set 0#2 s1.regs) (Register.BTypeNext.set 0#2 s2.regs) := by
  unfold UserContentRegsEq at h ⊢
  have he : userContentOf (Register.BTypeNext.set 0#2 s1.regs) (Register.BTypeNext.set 0#2 s2.regs) =
      Register.BTypeNext.set 0#2 (userContentOf s1.regs s2.regs) := rfl
  exact (congrArg _ h).trans he.symm

private theorem setBTypeCompatible_preserves (hint : BitVec 2) (s1 s2 : State)
    (h : UserContentRegsEq s1.regs s2.regs) :
    UserContentRegsEq
      (Register.BTypeCompatible.set (Forms.Branch.BTI.compatible hint s1.regs) s1.regs)
      (Register.BTypeCompatible.set (Forms.Branch.BTI.compatible hint s2.regs) s2.regs) := by
  have hc : Forms.Branch.BTI.compatible hint s1.regs = Forms.Branch.BTI.compatible hint s2.regs := by
    unfold Forms.Branch.BTI.compatible
    have same := userContentRegsEq_PSTATE_BTYPE h
    split
    · rfl
    · exact congrArg (fun b => b != 3#2) same
    · exact congrArg (fun b => b != 2#2) same
    · rfl
  rw [hc]
  unfold UserContentRegsEq at h ⊢
  generalize Forms.Branch.BTI.compatible hint s2.regs = compatible
  have he : userContentOf (Register.BTypeCompatible.set compatible s1.regs)
      (Register.BTypeCompatible.set compatible s2.regs) =
      Register.BTypeCompatible.set compatible (userContentOf s1.regs s2.regs) := rfl
  exact (congrArg _ h).trans he.symm

theorem btiBody_publicControlProg (bti : Bool) (x : Forms.Branch.BTI.Fields) :
    PublicControlProg (Forms.Branch.BTI.body bti x) :=
  PublicControlProg.setRegs_preserves (setBTypeCompatible_preserves x.hint)
    (eodW_publicControlProg bti _
      (PublicControlProg.setRegs_preserves setBTypeNext_preserves PublicControlProg.done))

theorem udfBody_publicControlProg (bti : Bool) (x : Forms.System.Udf.Fields) :
    PublicControlProg (Forms.System.Udf.body bti x) :=
  eodW_publicControlProg bti _ PublicControlProg.raise

end IsaWitness.Std.Leak
end
