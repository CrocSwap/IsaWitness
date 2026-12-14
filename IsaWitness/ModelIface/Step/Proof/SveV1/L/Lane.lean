/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Zero
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Byte

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def laneFill {vl : Nat} (active : Nat → Bool) (read : Nat → SailM (BitVec 8))
    (a : BitVec vl) (i : Nat) : SailM (BitVec vl) :=
  if active i then do
    let b ← read i
    pure (Fill.put i b a)
  else pure (Fill.put i 0#8 a)

theorem laneFold [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
    {p vl : Nat} (m : BitVec p) (d : Fin 32) (addr : Int → BitVec 64) (a : AccessDescriptor)
    (n i : Nat) (b : BitVec 8 × BitVec vl) (s t : State)
    (ok : (walk (loadStep m addr a) (fun x => writeZ d x.2) n i b).run s = .ok () t) :
    ∃ u v, ((List.range' i n).foldlM
      (laneFill (fun j => Mask.active m 8 j) (fun j => Mem_read (addr j) 1 a)) b.2) s =
        .ok v u ∧ (writeZ d v).run u = .ok () t := by
  induction n generalizing i b s with
  | zero => exact ⟨s, b.2, rfl, ok⟩
  | succ n ih =>
    rw [walk, loadStep] at ok
    rw [List.range', List.foldlM_cons, laneFill]
    cases active : Mask.active m 8 i
    · simp only [active, Bool.false_eq_true, ite_false] at ok ⊢
      exact ih (i+1) (b.1, Fill.put i 0#8 b.2) s ok
    · simp only [active, ite_true, pr.run_call, Call.run, Mem.Call.run] at ok ⊢
      cases step : Mem_read (addr i) 1 a s with
      | error e u => simp [step] at ok
      | ok v u =>
        simp only [bind, EStateM.bind, step, pure, EStateM.pure] at ok ⊢
        exact ih (i+1) (v, Fill.put i v b.2) u ok

variable {vl : Nat} {s t : State} {v z : BitVec vl}
  {active : Nat → Bool} {read : Nat → SailM (BitVec 8)}

theorem laneComplete {ids : List Nat}
    (run : (ids.foldlM (laneFill active read) v) s = .ok z t) :
    Completed read (ids.filter active) s t ∧
    ∀ j, 8 * j + 8 ≤ vl → j ∉ ids →
      z.extractLsb' (8*j) 8 = v.extractLsb' (8*j) 8 := by
  induction ids generalizing v s with
  | nil =>
    change EStateM.Result.ok v s = _ at run
    cases run
    exact ⟨.nil _, fun _ _ _ => rfl⟩
  | cons i ids ih =>
    rw [List.foldlM_cons, laneFill] at run
    rw [List.filter_cons]
    cases h : active i
    · simp only [h, Bool.false_eq_true, ite_false, bind, EStateM.bind, pure, EStateM.pure]
        at run ⊢
      obtain ⟨done, same⟩ := ih run
      refine ⟨done, ?_⟩
      intro j lim away
      simp only [List.mem_cons, not_or] at away
      rw [same j lim away.2, loadPutByte _ _ _ _ lim, ite_eq_right away.1]
    · simp only [h, ite_true] at run ⊢
      cases step : read i s with
      | error e u => simp only [bind, EStateM.bind, step] at run; cases run
      | ok b u =>
        simp only [bind, EStateM.bind, step, pure, EStateM.pure] at run
        obtain ⟨done, same⟩ := ih run
        refine ⟨.cons step done, ?_⟩
        intro j lim away
        simp only [List.mem_cons, not_or] at away
        rw [same j lim away.2, loadPutByte _ _ _ _ lim, ite_eq_right away.1]

theorem laneResult {n : Nat}
    (run : ((List.range' 0 n).foldlM (laneFill active read) v) s = .ok z t)
    (j : Nat) (hj : j < n) (lim : 8*j + 8 ≤ vl) :
    (active j = false ∧ z.extractLsb' (8*j) 8 = 0#8) ∨
    (active j = true ∧
      let pre := (List.range' 0 j).filter active
      ∃ before after tail, (List.range' 0 n).filter active = pre ++ j :: tail ∧
        Completed read pre s before ∧ read j before = .ok (z.extractLsb' (8*j) 8) after ∧
        Completed read tail after t) := by
  let rest := List.range' (j+1) (n-(j+1))
  have cut : List.range' 0 n = List.range' 0 j ++ j :: rest := by
    conv => lhs; rw [show n = j + (n - (j+1) + 1) by omega, ← List.range'_append]
    simp [List.range', rest]
  have away : j ∉ rest := by simp [rest, List.mem_range']; omega
  rw [cut, List.foldlM_append] at run
  cases first : ((List.range' 0 j).foldlM (laneFill active read) v) s with
  | error e u => simp only [bind, EStateM.bind, first] at run; cases run
  | ok a u =>
    simp only [bind, EStateM.bind, first] at run
    rw [List.foldlM_cons, laneFill] at run
    cases h : active j
    · simp only [h, Bool.false_eq_true, ite_false, bind, EStateM.bind, pure, EStateM.pure] at run
      left
      exact ⟨rfl, by rw [(laneComplete run).2 j lim away, loadPutByte _ _ _ _ lim, ite_eq_left rfl]⟩
    · simp only [h, ite_true] at run
      cases step : read j u with
      | error e b => simp only [bind, EStateM.bind, step] at run; cases run
      | ok b y =>
        simp only [bind, EStateM.bind, step, pure, EStateM.pure] at run
        obtain ⟨done, same⟩ := laneComplete run
        refine .inr ⟨rfl, u, y, rest.filter active, ?_, (laneComplete first).1, ?_, done⟩
        · simp [cut, List.filter_append, h]
        · rw [same j lim away, loadPutByte _ _ _ _ lim, ite_eq_left rfl]
          exact step

end IsaWitness.Std.SveV1.Bytes
