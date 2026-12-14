/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Kit.SimdControlFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLane

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
def seed := SimdReg.updateZ 0 1#2048 IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start.regs
open Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
private theorem run_test (c : State → Bool) (t e : Prog) (s : State) :
    (Prog.test c t e).run s = (if c s then t.run else e.run) s := rfl
private theorem run_bump (site : Nat) (k : Prog) (s : State) :
    (Prog.bump site k).run s = k.run (bumpState site s) := rfl
set_option exponentiation.threshold 4096

def Clears (p : Prog) : Prop :=
  ∀ s : State, s.regs = seed →
    ∃ t, p.run s = .ok () t ∧ t.regs = start.regs ∧ t.mem = s.mem

private theorem clearsControl : ControlClosed Clears where
  test := by
    intro c p q hp hq s hs
    rw [run_test]
    split
    · exact hp s hs
    · exact hq s hs
  bump := by
    intro site p hp s hs
    rw [run_bump]
    exact hp _ hs

private theorem clearBit (n : Int) (h : ValidImplementedVectorLength n) (b : Bool) :
    updatedZValue 1#2048 0#128 n b = 0#2048 := by
  simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide +kernel

private theorem cleared : updateZ 0 0#2048 seed = start.regs := by
  rfl

-- CORE: every legal vector length overwrites the only nonzero bit in the seeded register.
private theorem clearRegs (r : Regs) (hs : r = seed) (vl : Int)
    (valid : ValidImplementedVectorLength vl) (z : Bool) :
    updateZ 0 (updatedZValue r._Z[0] 0#128 vl z) r = start.regs := by
  have old : r._Z[0] = 1#2048 := by rw [hs]; decide +kernel
  rw [old, clearBit vl valid, hs]
  exact cleared

variable [sl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
private theorem clearsStore (enabled : Bool) :
    Clears (storeWith 0 (fun _ => 0#128) (fun r => if enabled then SimdLength.lengthAt r else 128))
      := by
  intro s hs
  let z := oracleChoiceSource.chooseAt .bool (nextLabel 514 s) s.choiceState
  let vl := if enabled then SimdLength.lengthAt s.regs else 128
  let t := { bumpState 514 s with
    regs := updateZ 0 (updatedZValue s.regs._Z[0] 0#128 vl z) s.regs }
  refine ⟨t, ?_, ?_, rfl⟩
  · simp [storeWith, t, z, vl, Prog.run, Undef.run, undefined_bool_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, pure] <;> rfl
  · have valid : ValidImplementedVectorLength vl := by
      unfold vl
      split
      · exact sl.roundedLength_valid _ _
      · unfold ValidImplementedVectorLength; decide
    exact clearRegs s.regs hs vl valid z

theorem clearsWrite [IsaWitness.ModelIface.Step.StepFacts] : Clears (writeV 0 (fun _ => 0#128)) :=
  clearsControl.test (lengthSetup clearsControl true (askEnabled clearsControl clearsStore))
    (lengthSetup clearsControl false (askEnabled clearsControl clearsStore))

end IsaWitness.Std.Leak.Split
