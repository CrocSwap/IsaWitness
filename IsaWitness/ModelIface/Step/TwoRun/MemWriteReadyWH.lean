/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.ModelIface.Step.TwoRun.MemWritePPairWH
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.FlatDefs
import IsaWitness.ModelIface.Step.TwoRun.FetchPairHDE

/-! Erased event and choice agreement for private successful STP writes. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
namespace IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem readyOfLane (laneOf : ∀ {s : State} {va : BitVec 64} {n k len : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)} {acc : AccessDescriptor}
    (_A : StoreAcc acc)
    (_hplan : ArchExport.Mem.Store.writePlan s va n = some plan)
    (_hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c)
    (_ok : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (_pos : 0 < len) (_bound : k + len ≤ n)
    (_qty : inQuantity16 (va + BitVec.ofNat 64 k) len) (_small : len ≤ 16),
    ∃ pa u, okResult (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)) =
      some (pa,u) ∧ (∀ i < len, isMMIO (pa + i) = false) ∧ pa + len ≤ 2 ^ 56 ∧
      ∀ i < len, (pa + i, u) ∈ plan)
    {pub : Nat → Prop} {s t : State} {acc : AccessDescriptor} {va : BitVec 64}
    {n : Nat} (size : n = 4 ∨ n = 8)
    (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (priv : ∀ plan, ArchExport.Mem.Store.writePlan s va (n * 2) = some plan → ∀ p ∈ plan, ¬ pub p.1)
    (ws : WriteReady s va acc (n * 2) true false) (wt : WriteReady t va acc (n * 2) true false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (aligned : isAligned va n = true) (v v' : BitVec (n * 2 * 8)) :
    ∃ x y, (Mem.Call.writeP va (n * 2) acc true v).run s = .ok () x ∧
      (Mem.Call.writeP va (n * 2) acc true v').run t = .ok () y ∧ x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y := by
  obtain ⟨c,plan,I,D,_,_,_,scope,pl,ok,le,_⟩ := ws
  obtain ⟨d,_,J,_,_,_,_,scope',_,_,le',_⟩ := wt
  have cfg := cfgAt_eq_of_walkRegsEqHDE (s₁ := s) (s₂ := t) r.regs va
  rw [I.cfg,J.cfg, Option.some.injEq] at cfg
  subst d
  simp only [Bool.or_eq_false_iff] at plain
  have A : StoreAcc acc := ⟨D.data,D.write,D.read,D.plain.1,D.plain.2.1,
    plain.1.1,plain.1.2,plain.2,D.plain.2.2⟩
  have loc (k len : Nat) := laneOf (k := k) (len := len) A pl (fun i hi => (scope i hi).cfg) ok
  simp only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq]
  by_cases qty : inQuantity16 va (n * 2)
  · obtain ⟨pa,u,hit,ram,bound,_⟩ := loc (k := 0) (len := n * 2) (by omega) (by omega)
      (by simpa using qty) (by omega)
    rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at hit
    refine qty_pairWH (n := n * 2) r.left.regime r.left.mde r.left.hde r.left.tlb r.left.rme
      r.right.mde r.right.hde r.right.tlb r.right.rme r.regs r.choice r.counters r.mem
      (tables va c _ I.cfg) I J gpr ?_ true v v' A r.left.mem r.right.mem (by omega)
      (by omega) (by simpa [show n * 2 / 2 = n by omega] using aligned) le le' qty
    obtain ⟨_,_,_,singleton⟩ := UserView.okResult_singleton _ pa u hit
    intro alt halt
    rw [singleton,List.mem_singleton] at halt
    subst alt
    exact ⟨_,_,_,_,rfl,ram,bound⟩
  have lane (k : Nat) (hk : k + n ≤ n * 2) (al : isAligned (va + BitVec.ofNat 64 k) n = true) :
      ∃ pa u, Lane n pub acc c s t (va + BitVec.ofNat 64 k) pa u ∧
        ∀ i < n, ¬ pub (pa + i) := by
    have q := inQuantity16_of_aligned (n := n) (by omega) al
    obtain ⟨pa,u,hit,ram,bound,mem⟩ := loc (k := k) (len := n) (by omega) hk
      q (by omega)
    have l := scope k (by omega)
    exact ⟨pa,u,⟨l,scope' k (by omega),hit,tables _ _ _ l.cfg,ram,bound,q,size⟩,
      fun i hi => priv plan pl _ (mem i hi)⟩
  obtain ⟨_,_,a,p⟩ := lane 0 (by omega) (by simpa using aligned)
  rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at a
  obtain ⟨_,_,b,_⟩ := lane n (by omega) (by
    rcases size with rfl | rfl <;>
      simp only [isAligned, beq_iff_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at aligned ⊢
    all_goals omega)
  exact cross_pairWH a b r p gpr A aligned le le' qty v v'

/-- One translation quantity suffices for both scalar stores and aligned register pairs. -/
theorem singleOfLane (laneOf : ∀ {s : State} {va : BitVec 64} {n k len : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)} {acc : AccessDescriptor}
    (_A : StoreAcc acc)
    (_hplan : ArchExport.Mem.Store.writePlan s va n = some plan)
    (_hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c)
    (_ok : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (_pos : 0 < len) (_bound : k + len ≤ n)
    (_qty : inQuantity16 (va + BitVec.ofNat 64 k) len) (_small : len ≤ 16),
    ∃ pa u, okResult (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)) =
      some (pa,u) ∧ (∀ i < len, isMMIO (pa + i) = false) ∧ pa + len ≤ 2 ^ 56 ∧
      ∀ i < len, (pa + i, u) ∈ plan)
    {pub : Nat → Prop} {s t : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    (pair : Bool) (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (ws : WriteReady s va acc n pair false) (wt : WriteReady t va acc n pair false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (qty : inQuantity16 va n) (aligned : isAligned va (if pair then n / 2 else n) = true) (v v' : BitVec (n * 8)) :
    ∃ x y, (Mem.Call.writeP va n acc pair v).run s = .ok () x ∧
      (Mem.Call.writeP va n acc pair v').run t = .ok () y ∧ x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y := by
  obtain ⟨c,plan,I,D,_,_,hp,scope,pl,ok,le,_⟩ := ws
  obtain ⟨d,_,J,_,_,_,_,scope',_,_,le',_⟩ := wt
  have cfg := cfgAt_eq_of_walkRegsEqHDE (s₁ := s) (s₂ := t) r.regs va
  rw [I.cfg,J.cfg, Option.some.injEq] at cfg
  subst d
  simp only [Bool.or_eq_false_iff] at plain
  have A : StoreAcc acc := ⟨D.data,D.write,D.read,D.plain.1,D.plain.2.1,
    plain.1.1,plain.1.2,plain.2,D.plain.2.2⟩
  have loc (k len : Nat) := laneOf (k := k) (len := len) A pl (fun i hi => (scope i hi).cfg) ok
  simp only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq]
  obtain ⟨pa,u,hit,ram,bound,_⟩ := loc (k := 0) (len := n) (by omega) (by omega)
    (by simpa using qty) (by omega)
  rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at hit
  refine qty_pairWH (n := n) r.left.regime r.left.mde r.left.hde r.left.tlb r.left.rme
    r.right.mde r.right.hde r.right.tlb r.right.rme r.regs r.choice r.counters r.mem
    (tables va c _ I.cfg) I J gpr ?_ pair v v' A r.left.mem r.right.mem size
    (fun h => (hp h).1) aligned le le' qty
  obtain ⟨_,_,_,singleton⟩ := UserView.okResult_singleton _ pa u hit
  intro alt halt
  rw [singleton,List.mem_singleton] at halt
  subst alt
  exact ⟨_,_,_,_,rfl,ram,bound⟩

/-- Aligned scalar stores have the same erased trace for independently chosen data. -/
theorem scalarOfLane (laneOf : ∀ {s : State} {va : BitVec 64} {n k len : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)} {acc : AccessDescriptor}
    (_A : StoreAcc acc)
    (_hplan : ArchExport.Mem.Store.writePlan s va n = some plan)
    (_hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c)
    (_ok : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (_pos : 0 < len) (_bound : k + len ≤ n)
    (_qty : inQuantity16 (va + BitVec.ofNat 64 k) len) (_small : len ≤ 16),
    ∃ pa u, okResult (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)) =
      some (pa,u) ∧ (∀ i < len, isMMIO (pa + i) = false) ∧ pa + len ≤ 2 ^ 56 ∧
      ∀ i < len, (pa + i, u) ∈ plan)
    {pub : Nat → Prop} {s t : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    (r : Related pub s t)
    (tables : ∀ q c ac, cfgAt s q = some c →
      ∀ a ∈ (translate c (memOf s) ac q).reads, ∀ i < 8, pub (a + i))
    (ws : WriteReady s va acc n false false) (wt : WriteReady t va acc n false false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (qty : inQuantity16 va n) (aligned : isAligned va n = true) (v v' : BitVec (n * 8)) :
    ∃ x y, (Mem.Call.write va n acc v).run s = .ok () x ∧
      (Mem.Call.write va n acc v').run t = .ok () y ∧ x.choiceOcc = y.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s x t y := by
  simpa only [Mem.Call.run, Mem_set, Mem_set__1, Sail.BitVec.castWidth_eq] using
    singleOfLane laneOf false r tables ws wt gpr plain size qty aligned v v'

end IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
end
