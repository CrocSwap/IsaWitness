/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSplitLeaves

public import IsaWitness.ModelIface.Step.Export.UserEightRead

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open Base
private theorem zeroOfBytes (v : BitVec (8*8))
    (h : ∀ i < 8, v.extractLsb' (8 * i) 8 = 0#8) : v = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (fun x : BitVec 8 => x.getLsbD (j%8)) (h (j/8) (by omega))
  simp only [BitVec.getLsbD_extractLsb', show j%8 < 8 by omega, decide_true, Bool.true_and,
    show 8*(j/8) + j%8 = j by omega] at e
  simpa using e


theorem low_read [IsaWitness.ModelIface.ModelFacts.ForArch]
    [h : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts] :
    ∃ t, Mem_read 0xff8#64 8 simd initial = .ok 0#64 t ∧
      t.regs = initial.regs ∧ t.mem = initial.mem := by
  have data : DataLoadAcc simd := ⟨.inr rfl,rfl,rfl,rfl,rfl,rfl⟩
  have chunks : ∀ alt ∈ (translate (cfg 0xff8#64) (memOf initial) (accessOf simd true)
    0xff8#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧
        pa + 8 ≤ 2 ^ 56 ∧ ∀ i < 8, ((applyUpdate (cfg 0xff8#64).ee initial.mem alt.update).get?
          (pa + i)).isSome := by
    intro alt ha
    obtain ⟨⟨a,g,p,ok⟩, hu⟩ := low_leaf ha
    refine ⟨_, _, _, _, ok, by decide +kernel, by decide, ?_⟩
    intro i hi
    rw [hu, applyUpdate, initial_get]
    have backed : ∀ j : Fin 8, (peekByte (0x20ff8 + j.val)).isSome := by decide +kernel
    exact backed ⟨i,hi⟩
  obtain ⟨v,t,run,alt,ha,pa,a,g,p,ok,hr,hm,vals,_⟩ :=
    h.memRead2_quantitySingle_run (n := 8) false first data mem (by decide)
      (by unfold inQuantity16; decide) rfl (by decide +kernel) (fun o => by cases o) chunks
  obtain ⟨⟨_,_,_,ho⟩,hu⟩ := low_leaf ha
  rw [ho] at ok
  cases ok
  rw [hu] at hm vals

  have vz : v = 0#64 := by
    apply zeroOfBytes
    intro i hi
    have e : initial.mem.get? (0x20ff8 + i) = some (v.extractLsb' (8 * i) 8) := vals i hi
    rw [initial_get] at e
    have z : ∀ j : Fin 8, peekByte (0x20ff8 + j.val) = some 0#8 := by decide +kernel
    exact Option.some.inj (e.symm.trans (z ⟨i,hi⟩))
  subst v
  refine ⟨t,?_,hr,hm⟩
  exact Leak.read_eight_ok run

end IsaWitness.Release.Instruction.Lanes.Split
