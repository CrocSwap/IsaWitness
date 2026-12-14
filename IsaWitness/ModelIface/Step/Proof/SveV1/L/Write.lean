/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.B.Entry
public import IsaWitness.ModelIface.Step.Interface.SveV1.BWalk

public section
namespace IsaWitness.Std.SveV1.Bytes
open Sail ArmFull ArmFull.Functions SimdAccess SimdLength
set_option autoImplicit false

theorem loadWrite [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
    [pl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
    {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    ∃ t zero, (writeZ d v).run s = .ok () t ∧ t.events = s.events ∧ t.mem = s.mem ∧
      t.regs = SimdReg.updateZ d (SimdReg.updatedZValue s.regs._Z[d] v n zero) s.regs := by
  let ks := lengthSites (streaming s.regs) s.regs
  let u := skipState ks s
  have same : u.regs = s.regs := congrArg (·.regs) (skipOnly ks s)
  have wr : (writeZ d v).run s = (SimdReg.store d (fun _ => v) n).run u := by
    cases h : streaming s.regs <;>
      simp only [writeZ, testRegs, pr.run_test, h, Bool.false_eq_true, ite_false, ite_true,
        pl.lengthSetup_run, u, ks] <;> rfl
  obtain ⟨b,hb⟩ : ∃ v, Undef.run .bool (nextLabel 514 u) (bumpState 514 u) =
      .ok v (bumpState 514 u) := ⟨_,rfl⟩
  rw [wr, SimdReg.store, SimdReg.storeWith, pr.run_choose, hb]
  have frame := skipOnly ks s
  refine ⟨_, b, rfl, congrArg (·.events) frame, congrArg (·.mem) frame, ?_⟩
  change SimdReg.updateZ d (SimdReg.updatedZValue u.regs._Z[d] v n b) u.regs = _
  rw [same]

end IsaWitness.Std.SveV1.Bytes
