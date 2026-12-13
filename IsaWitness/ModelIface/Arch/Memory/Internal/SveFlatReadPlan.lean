/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.SveLoadRead2
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Memory.Internal.ReadPlanBranches
import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadPair

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- The read plan for an aligned non-pair transfer within a single quantity,
including SVE. Specializing to one byte discharges the alignment conditions. -/
theorem readQuantity_planV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat} {hi : Bool} {plan : List (Nat × Option LeafUpdate)}
    (I : InScopeV2 s va acc c) (A : DataLoadAccV2 acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hq : inQuantity16 va n) (hal : isAligned va n = true)
    (hv : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hplan : readPlan s va n = some plan) (hok : PlanOk s va acc n plan)
    (hpres : ∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome)
    (hle : runVal (BigEndian acc.acctype) s = some false) :
    ∃ v u, Mem_read__2 va n acc false hi s = .ok v u ∧
      u.regs = s.regs ∧ (∀ i < n, v.extractLsb' (8 * i) 8 = planByte c.ee plan s.mem i) ∧
      u.mem = planUpd c.ee plan s.mem n ∧
      u.choiceState = s.choiceState ∧ u.cycleCount = s.cycleCount ∧ u.sailOutput = s.sailOutput :=
          by
  have hn0 : 0 < n := by omega
  have bound := inQuantity16_toNat hq (by omega) (by omega)
  let base := plan.getD 0 (0, none)
  let access : Access := { fetch := false, read := true, write := false, aligned := isAligned va n }
  have first : okResult (translate c (memOf s) access va) = some base := by
    have e := readPlan_entry hplan (i := 0) hn0
    rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at e
    simpa only [readAt?, I.cfg, Option.bind_eq_bind, Option.bind_some, access, base] using e
  have align : IsAligned__1 va (n : Int) = true := (readAlignment_eq va hn).trans hal
  have align_eq : translate c (memOf s) (accessOf acc (IsAligned__1 va (n : Int))) va =
      translate c (memOf s) access va := by
    unfold accessOf access
    rw [A.read, A.write, align, hal]
    rcases A.data with kind | kind | kind <;> rw [kind] <;> rfl
  have entries : ∀ i < n, plan.getD i (0, none) = (base.1 + i, base.2) := by
    intro i hi
    obtain ⟨config, ok⟩ := translateLaneQ s va c access I.cfg base.1 base.2
      first i (by omega)
    have e := readPlan_entry hplan hi
    unfold readAt? at e
    simp only [config, Option.bind_eq_bind, Option.bind_some] at e
    change okResult (translate c (memOf s) access (va + BitVec.ofNat 64 i)) = _ at e
    exact Option.some.inj (e.symm.trans ok)
  have hlen := readPlan_length hplan
  have hupd : ∀ k, 0 < k → k ≤ n → planUpd c.ee plan s.mem k = applyUpdate c.ee s.mem base.2 := by
    intro k hk hkn
    simpa only [Nat.zero_add, planUpd, List.take_zero, List.foldl_nil] using
      planUpd_uniformChunk c.ee s.mem plan 0 k base.2 hk (by omega)
        (fun i hi => by
          have entry := congrArg Prod.snd (entries i (by omega))
          simpa only [Nat.zero_add] using entry)
  have hmemP : ∀ i < n, (base.1 + i, base.2) ∈ plan := by
    intro i hi
    rw [← entries i hi]
    exact readPlan_entry_mem (by omega)
  obtain ⟨attrs, ng, gp, alternatives⟩ := UserView.okResult_singleton _ base.1 base.2
    first
  have good : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (n : Int))) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome := by
    intro alt member
    rw [align_eq, alternatives, List.mem_singleton] at member
    subst alt
    have regular (i : Nat) (hi : i < n) : isMMIO (base.1 + i) = false :=
      hok.1 (base.1 + i, base.2) (hmemP i hi)
    refine ⟨base.1, attrs, ng, gp, rfl, regular, ?_, ?_⟩
    · have hw := hok.2.1 _ (hmemP (n - 1) (by omega))
      change base.1 + (n - 1) + 1 ≤ 2 ^ 56 at hw
      omega
    · intro i hi
      have present := hpres i hi
      rwa [hupd _ (by omega) (by omega), entries i hi] at present
  obtain ⟨v, u, ran, alt, memAlt, pa, a, g, p, success, regs, memory, bytes, hc, hy, ho, -⟩ :=
    memRead2_quantitySingle_runV2 hi I A M hn hq hv hle (fun _ => align) good
  rw [align_eq, alternatives, List.mem_singleton] at memAlt
  subst alt
  cases success
  refine ⟨v, u, ran, regs, ?_, memory.trans (hupd n hn0 (Nat.le_refl n)).symm, hc, hy, ho⟩
  intro i hi
  unfold planByte
  rw [hupd _ (by omega) (by omega), entries i hi, Std.ExtHashMap.getD_eq_getD_getElem?]
  change _ = ((applyUpdate c.ee s.mem base.2).get? (base.1 + i)).getD 0
  have b : (applyUpdate c.ee s.mem base.2).get? (base.1 + i) = _ := bytes i hi
  rw [b, Option.getD_some]

end IsaWitness.Std.Mem.Store
end
