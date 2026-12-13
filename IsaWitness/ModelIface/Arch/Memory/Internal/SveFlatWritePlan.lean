/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.SveStoreOrd
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreOrd

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- A successful aligned V2 transfer realizes the byte plan.
Descriptor writes are kept separate from the bytes in the plan. -/
theorem storeDataAlignedPlanV2 (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair
    hi : Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScopeV2 s va acc c) (A : DataStoreAccV2 acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true) (hq : inQuantity16
        va n)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (permitted : pair = true → (n = 8 ∨ n = 16) ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    ∃ s', Mem_set__2 va n acc pair hi v s = .ok () s' ∧
      (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = plan.zipIdx.foldl (fun m entry =>
        (applyUpdate c.ee m entry.1.2).insert entry.1.1
          ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * entry.2) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  have hacc : accessOf acc true = { fetch := false, read := false, write := true, aligned := true }
      := by
    unfold accessOf; rw [A.read, A.write]; rcases A.data with h | h | h <;> rw [h] <;> rfl
  have hal' : va.toNat % n = 0 := by unfold isAligned at hal; simpa using hal
  have hn1 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  unfold writePlan at hplan
  rw [hal] at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) true = some (plan.getD i (0, none)) := by
    intro i hi
    have := mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
    simpa using this
  have hp0 := hpl 0 hn1
  rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at hp0
  unfold writeAt? at hp0
  simp only [I.cfg, Option.bind_eq_bind, Option.bind_some] at hp0
  cases hq0 : plan.getD 0 (0, none) with
  | mk pa0 u0 =>
  rw [hq0] at hp0
  have ⟨attrs, nG, gp, alternatives⟩ := UserView.okResult_singleton _ pa0 u0 hp0
  have hget : ∀ i < n, plan.getD i (0, none) = (pa0 + i, u0) := by
    intro i hi
    obtain ⟨cfgi, oki⟩ := translateLane hn s va c _ I.cfg hal' pa0 u0 hp0 i hi
    have h := hpl i hi
    unfold writeAt? at h
    simp only [cfgi, Option.bind_eq_bind, Option.bind_some, oki, Option.some.injEq] at h
    exact h.symm
  have hplanEq : plan = (List.range n).map (fun i => (pa0 + i, u0)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have e : plan.getD i (0, none) = plan[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      rw [← e, hget i (by omega)]
      simp
  have hmemP : ∀ i < n, (pa0 + i, u0) ∈ plan := by
    intro i hi; rw [hplanEq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          := by
    intro alt halt
    rw [hacc, alternatives, List.mem_singleton] at halt
    subst halt
    refine ⟨pa0, attrs, nG, gp, rfl, fun i hi => hmmio (pa0 + i, u0) (hmemP i hi), ?_⟩
    have := hwrapP (pa0 + (n - 1), u0) (hmemP (n - 1) (by omega))
    simp only at this
    omega
  obtain ⟨u, s', hrun, post⟩ := memSet2_alignedTransfer_runV2 pair hi v I A.data A.plain.2.1 M hn
      hal hq permitted hle hall hv
  cases u
  obtain ⟨alt, halt, pa, a, g, p, hok, hregs, hmem, -, -, hc, hy, ho, -⟩ := post
  rw [hacc, alternatives, List.mem_singleton] at halt
  subst halt
  cases hok
  have hout : ∀ i < n, UserView.OutsideLeafWrite u0 (pa0 + i) := by
    intro i hi uu huu j hj heq
    have hin := (updateIsFlags c (memOf s) _ va _ uu (by
        rw [alternatives]; exact List.mem_singleton_self _)
      huu).2.1
    have hd := hdesc 0 hn1 c (by
        rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va]; exact I.cfg)
      uu.addr (by rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va, hacc]; exact hin) j
          hj
      (pa0 + i, u0) (hmemP i hi)
    exact hd heq.symm
  refine ⟨s', hrun, fun x => cfgAt_regs_only s s' x hregs, ?_, hc, hy, ho⟩
  rw [hmem, hplanEq]
  exact (planFold c.ee s.mem pa0 u0 n hn1 _ hout).symm

end IsaWitness.Std.Mem.Store
end
