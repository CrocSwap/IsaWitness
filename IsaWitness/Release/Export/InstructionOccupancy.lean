/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.JoinBI
public import IsaWitness.Release.Export.SveV1.L.Distinct
public import IsaWitness.Release.Export.SveV1.P.AccessPath
public import IsaWitness.Release.Export.WalkCongr
public import IsaWitness.Release.Export.Observed.BankChecks
import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.InstructionOccupancy
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem chip : ∃ r, MatchesChipFull gb10 r :=
  ⟨_, UpperWitness.matched⟩

theorem walk : ∃ s t : State, WalkRegsEq s.regs t.regs := by
  haveI := stepSupplier
  exact ⟨UpperWitness.sample, UpperWitness.sample, walkRegsEq_refl _⟩

theorem vector : ∃ (a b : UserRegs) (vs : List (Fin 32)),
    {a with vlow := b.vlow} = b ∧ (∀ j, j ∉ vs → a.vlow j = b.vlow j) := by
  let a := projRegs UpperWitness.sample
  let b := {a with vlow := fun i => if i = 1 then 3 else a.vlow i}
  refine ⟨a, b, [1], rfl, ?_⟩
  intro j hj
  simp only [List.mem_singleton] at hj
  simp [b, hj]

theorem twoRows : ∃ (α : Type) (_ : BEq α), LawfulBEq α ∧ ∃ xs : List α, xs.Nodup :=
  ⟨Nat, inferInstance, inferInstance, [0, 1], by decide⟩

theorem twoLanes : ∃ (p : BytePlan) (ids : List Nat),
    p.vlBits = 128 ∧ (∀ i ∈ ids, i ∈ p.lanes) ∧ ids.Nodup := by
  refine ⟨⟨0, 128, 0, 3⟩, [0, 1], rfl, ?_, by decide⟩
  intro i h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide +kernel

theorem cntbSite : ∃ w k, Libc.Site w k :=
  ⟨0x0420e3e0#32, .cntb, by rfl, Or.inl rfl⟩

theorem selected : ∃ k w floor, select w floor = some (.extra k) := by
  obtain ⟨w, k, h⟩ := cntbSite
  exact ⟨k, w, some (-1), h.1⟩

open IsaWitness.Forms.Impl.Forms.Sve

theorem cntbBody : ∃ (_ : Prog) (s : State), MatchesChipFull gb10 s.regs :=
  ⟨Cntb.body true { imm4 := 0, pattern := 31, rd := 0 }, _, UpperWitness.matched⟩

end IsaWitness.Release.InstructionOccupancy
