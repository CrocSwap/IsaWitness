/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreAccV2
public import IsaWitness.ModelIface.Arch.Fetch.SveFetchTransport
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof
import IsaWitness.ModelIface.Arch.Memory.Defs.StoreProof

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem StoreAccV2.kindT {acc : AccessDescriptor} (A : StoreAccV2 acc) :
    TranslateKind acc.acctype :=
  (DataKind.translateKind A.gpr)

theorem StoreAccV2.be {acc : AccessDescriptor} (A : StoreAccV2 acc) :
    BigEndian acc.acctype = BigEndian .AccessType_GPR := by
  rcases A.gpr with h | h | h <;> rw [h]
  all_goals rfl

theorem storeSingle_runV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (aligned : Bool) (v : BitVec (n * 8)) (I : InScopeV2 s va acc c) (A : StoreAccV2 acc)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc aligned false v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
                     (Sail.BitVec.castWidth v) s') := by
  unfold AArch64_MemSingle_set__1
  refine Runs.bind (Runs.assert ?_ ?_)
  · rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.ofOk (v := true) (by
      unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, Mlse2]) ?_)
  simp only [↓reduceIte]
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.assert h16 (Runs.pure (Runs.assert hq ?_)))))
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false) (by
      unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, Mmte2]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind ((translateAddressV2 I A.kindT aligned (n : Int)).mono fun ad u h => ?_)
  obtain ⟨alt, halt, evs, hag, hupd, hacc⟩ := h
  obtain ⟨pa, a, g, p, hok, hmm, hwrap⟩ := hall alt halt
  rw [hok] at hag
  obtain ⟨hva, hst, hpa, hps, hattr⟩ := hag
  have hf : IsFault ad = false := by unfold IsFault; rw [hst]; rfl
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have htr : acc.transactional = false := I.plain.1
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [Exception.isFeatureImplemented_run]) ?_)
  simp only [htr, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.false_and, if_false]
  have hlb : leafBase acc (translate c (memOf s) (accessOf acc aligned) va) s = s := by
    unfold leafBase; split
    · exact regsAt_data (by rcases A.gpr with h | h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [hlb] at hupd
  obtain ⟨Ur, Um, Ue, Uc, Uy, Uo, Ut⟩ := hupd
  have hu : u.regs = s.regs := Ur
  have hmte : featureAt u.regs .FEAT_MTE2 = false := by rw [hu]; exact Mmte2
  have hspe : Register.SPESampleInFlight.get u.regs = false := by rw [hu]; exact I.noSPE
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  have hmm' : ∀ i < n, (pa + i) >>> 16 ≠ GIC_BASE.toNat ∧ (pa + i) >>> 16 ≠ UART_BASE.toNat := by
    intro i hi
    have := hmm i hi
    unfold isMMIO at this
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
    exact this
  have hGB : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)).toNat =
      GIC_BASE.toNat := by decide
  have hUB : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)).toNat =
      UART_BASE.toNat := by
    decide
  have h0 := hmm' 0 hn1
  rw [Nat.add_zero, ← hpa] at h0
  have hG' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne _ _ (by rw [hGB]; exact h0.1)
  have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne _ _ (by rw [hUB]; exact h0.2)
  refine Runs.ite (fun _ => ?_) (fun _ => ?_) <;>
  · refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
      (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, hmte]) (Runs.pure ?_)))
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.ofOk (v := false) (by
        simp only [PreSail.readReg]; exact congrArg (fun b => EStateM.Result.ok b u) hspe) ?_)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
      Runs.frameOk (FrameOk.undefPMRS _) fun _ t2 f2 => ?_))
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
      Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
    simp only [A.plain.1, A.plain.2.1, A.plain.2.2.1, A.plain.2.2.2.1, A.plain.2.2.2.2.1,
        Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    refine Runs.bind (Runs.ite (fun _ => Runs.pure ?_) (fun _ => Runs.ite (fun _ => Runs.pure ?_)
      (fun _ => Runs.ofOk (v := false) (impdef_lse2 _) ?bytes)))
    case bytes =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      obtain ⟨Fr, Fm, Fe, Fc, Fy, Fo, Ft⟩ := ((f1.trans f2).trans f3).trans f4
      let v' : BitVec (8 * n) := Sail.BitVec.castWidth v
      refine Runs.bind (Runs.bind ((runs_forIn_bounds n _
        (fun i (b : AddressDescriptor × PhysMemRetStatus) t =>
          (i < n → b.1.paddress.address.toNat = pa + i) ∧ t.regs = t4.regs ∧
          t.mem = ((List.range i).map fun j => (pa + j, v'.extractLsb' (8 * j) 8)).foldl
            (fun m p => m.insert p.1 p.2) t4.mem ∧
          (∃ L, t.events.toList = t4.events.toList ++ L ∧
            memAccesses L = (List.range i).map fun j => (true, pa + j, 1)) ∧
          t.choiceState = t4.choiceState ∧ t.cycleCount = t4.cycleCount ∧ t.sailOutput =
              t4.sailOutput ∧
          t.tags = t4.tags)
        ?step _ t4 ⟨fun _ => by rw [hpa]; rfl, rfl, rfl, ⟨[], by simp, rfl⟩, rfl, rfl, rfl, rfl⟩
            ?hr).mono
        fun b t h => Runs.pure (Runs.pure ?fin)))
      case hr =>
        rw [Int.toNatChecked_of_nonneg _ (by omega)]
        simp only [RangeFold.bounds, IntRange.mk.injEq, true_and, and_true]
        omega
      case step =>
        intro i hi b t hI
        obtain ⟨ha, hr, hm, ⟨L, hL, hLm⟩, hc, hy, ho, ht⟩ := hI
        have ha := ha hi
        refine Runs.bind ((physMemWrite_run b.1 1 acc _ t rfl
          (slice_ne _ _ (by rw [hUB, ha]; exact (hmm' i hi).2))).mono fun st t' h => ?_)
        obtain ⟨hf2, hm5, hr5, hc5, hy5, ho5, ht5, e, he5, hme⟩ := h
        rw [ha] at hme
        simp only [hf2, Bool.false_eq_true, ↓reduceIte]
        refine Runs.pure ⟨_, rfl, ?_, hr5.trans hr, ?_, ⟨L ++ [e], ?_, ?_⟩, hc5.trans hc, hy5.trans
            hy,
          ho5.trans ho, trivial⟩
        · intro live
          have h1 : b.1.paddress.address.toNat + 1 < 2 ^ 56 := by
            rw [ha]; omega
          show (Sail.BitVec.addInt b.1.paddress.address 1).toNat = pa + (i + 1)
          rw [addInt_one_toNat _ h1, ha]; omega
        · rw [hm5, hm, List.range_succ, List.map_append, List.foldl_append, ha]
          simp only [storeBytes, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
              List.map_cons,
            List.map_nil, Fin.val_zero, Nat.add_zero, Nat.mul_zero]
          rw [byte_eq]
        · rw [he5, Array.toList_push, hL, List.append_assoc]
        · rw [memAccesses_append, hLm, hme, List.range_succ, List.map_append]; rfl
      case fin =>
        obtain ⟨-, hr, hm, ⟨L, hL, hLm⟩, hc, hy, ho, ht⟩ := h
        have hev : t.events.toList = s.events.toList ++ (evs ++ L) := by
          rw [hL, Fe, Ue, List.append_assoc]
        unfold StorePost
        refine ⟨alt, halt, pa, a, g, p, hok, hr.trans (Fr.trans Ur), ?_, ?_, ?_,
          hc.trans (Fc.trans Uc), hy.trans (Fy.trans Uy), ho.trans (Fo.trans Uo), ht.trans (Ft.trans
              Ut)⟩
        · rw [hm, Fm, Um, storeBytes, ofFn_eq_range_map n (fun j =>
            (pa + j, v'.extractLsb' (8 * j) 8))]
        · right
          rw [hev, ← Array.length_toList, List.drop_left, memAccesses_append, hacc, hLm,
            ofFn_eq_range_map n (fun j => (true, pa + j, 1))]
        · rw [hev, ← Array.length_toList, List.take_left]
    all_goals
      simp only [↓reduceIte]
      refine Runs.bind ((physMemWrite_run ad n acc _ t4 ?_ ?_).mono fun st t5 h5 => ?_)
      · rw [hG', Bool.and_false]
      · exact hU'
      obtain ⟨hf2, hm5, hr5, hc5, hy5, ho5, ht5, e, he5, hme⟩ := h5
      simp only [hf2, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Fr, Fm, Fe, Fc, Fy, Fo, Ft⟩ := ((f1.trans f2).trans f3).trans f4
      have hev : t5.events.toList = s.events.toList ++ (evs ++ [e]) := by
        rw [he5, Fe, Array.toList_push, Ue, List.append_assoc]
      refine Runs.pure ?_
      unfold StorePost
      refine ⟨alt, halt, pa, a, g, p, hok, hr5.trans (Fr.trans Ur), by rw [hm5, Fm, Um, hpa], ?_,
          ?_,
        hc5.trans (Fc.trans Uc), hy5.trans (Fy.trans Uy), ho5.trans (Fo.trans Uo), ht5.trans
            (Ft.trans Ut)⟩
      · left; rw [hev, ← Array.length_toList, List.drop_left, memAccesses_append, hacc, hme, hpa]
      · rw [hev, ← Array.length_toList, List.take_left]

end IsaWitness.Std.Mem.Store
end
