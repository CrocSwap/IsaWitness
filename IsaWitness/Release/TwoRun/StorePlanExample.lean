/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ram
public import IsaWitness.ModelIface.Arch.Interface.Defs.UserStorePlan

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Instruction.Atomic.Synthetic

open IsaWitness.Std.ArchExport.Mem.Store
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section

private def plan := (List.range 8).map (fun i => (0x20000 + i, (none : Option LeafUpdate)))

private def wr : Access := ⟨false, false, true, true⟩

private def okByte (i : Nat) (r : Result) : Bool :=
  match okResult r with
  | some (a, none) => a == 0x20000 + i && r.reads == [0,4096,8192,12288]
  | _ => false

private theorem unpack (i : Nat) (r : Result) (h : okByte i r) :
    okResult r = some (0x20000 + i, none) ∧ r.reads = [0,4096,8192,12288] := by
  unfold okByte at h
  split at h <;> simp_all

private theorem walk8 : ∀ i : Fin 8,
    let r := translate config byte wr (0#64 + BitVec.ofNat 64 i.val)
    okResult r = some (0x20000 + i.val, none) ∧
    r.reads = [0,4096,8192,12288] := by
  have good : ∀ i : Fin 8, okByte i (translate config byte wr (0#64 + BitVec.ofNat 64 i.val)) :=
    by decide +kernel
  exact fun i => unpack i _ (good i)

private theorem mkPlan {s : State} (hm : memOf s = byte)
    (hc : ∀ i : Fin 8, cfgAt s (0#64 + BitVec.ofNat 64 i.val) = some config) :
    writePlan s 0#64 8 = some plan := by
  have aux (l : List Nat) (h : ∀ i ∈ l, i < 8) :
      l.mapM (fun i => writeAt? s (0#64 + BitVec.ofNat 64 i) true) =
        some (l.map (fun i => (0x20000 + i, none))) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi : i < 8 := h i (.head _)
      have hi' : writeAt? s (0#64 + BitVec.ofNat 64 i) true = some (0x20000 + i, none) := by
        unfold writeAt?
        have c := hc ⟨i, hi⟩
        simp only at c
        rw [c, hm]
        exact (walk8 ⟨i,hi⟩).1
      rw [List.mapM_cons, hi', ih (fun j hj => h j (.tail _ hj))]
      rfl
  exact aux _ (fun _ h => List.mem_range.mp h)

theorem plan8 {s : State} {acc : AccessDescriptor} (hm : memOf s = byte)
    (hc : ∀ i : Fin 8, cfgAt s (0#64 + BitVec.ofNat 64 i.val) = some config)
    (ha : accessOf acc true = ⟨false,false,true,true⟩) :
    ∃ ps, writePlan s 0#64 8 = some ps ∧ PlanOk s 0#64 acc 8 ps := by
  refine ⟨plan, mkPlan hm hc, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hg : ∀ i : Fin 8, isMMIO (0x20000 + i.val) = false := by decide +kernel
    exact hg ⟨i,List.mem_range.mp hi⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi
    dsimp
    omega
  · intro i hi c hcfg a hread j hj p hp
    have he : config = c := Option.some.inj ((hc ⟨i,hi⟩).symm.trans hcfg)
    subst c
    rw [hm, ha] at hread
    have hr := (walk8 ⟨i,hi⟩).2
    change a ∈ (translate config byte wr (0#64 + BitVec.ofNat 64 i)).reads at hread
    simp only at hr
    rw [hr] at hread
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    simp at hread
    dsimp
    omega

/-- The synthetic eight-byte plan is contiguous and makes no page-table updates. -/
theorem plan8Eq {s : State} (hm : memOf s = byte)
    (hc : ∀ i : Fin 8, cfgAt s (0#64 + BitVec.ofNat 64 i.val) = some config) :
    writePlan s 0#64 8 = some ((List.range 8).map (fun i => (0x20000 + i, none))) :=
  mkPlan hm hc

end
end IsaWitness.Release.TwoRun.Store
