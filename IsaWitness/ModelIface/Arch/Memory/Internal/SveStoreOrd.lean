/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.DataStoreAccV2
public import IsaWitness.ModelIface.Arch.Fetch.SveFetchTransport
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreOrd
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreOrd

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem DataStoreAccV2.kindT {acc : AccessDescriptor} (A : DataStoreAccV2 acc) :
    TranslateKind acc.acctype :=
  (DataKind.translateKind A.data)

theorem DataStoreAccV2.be {acc : AccessDescriptor} (A : DataStoreAccV2 acc) :
    BigEndian acc.acctype = BigEndian .AccessType_GPR := by
  rcases A.data with h | h | h <;> rw [h]
  all_goals rfl

private theorem storeSingleAlignedData_runV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat}
    (pair : Bool) (v : BitVec (n * 8)) (I : InScopeV2 s va acc c)
    (dataKind : DataKind acc.acctype)
    (notAtomic : acc.atomicop = false)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (permitted : pair = true → (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc true pair v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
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
  simp only [Bool.false_and, Bool.false_eq_true]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind ((translateAddressV2 I (DataKind.translateKind dataKind) true (n : Int)).mono fun
      ad u h => ?_)
  obtain ⟨alt, halt, evs, hag, hupd, hacc⟩ := h
  obtain ⟨pa, a, g, p, hok, hmm, hwrap⟩ := hall alt halt
  rw [hok] at hag
  obtain ⟨hva, hst, hpa, hps, hattr⟩ := hag
  have hf : IsFault ad = false := by unfold IsFault; rw [hst]; rfl
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have htr : acc.transactional = false := I.plain.1
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [Exception.isFeatureImplemented_run]) ?_)
  simp only [htr, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have hlb : leafBase acc (translate c (memOf s) (accessOf acc true) va) s = s := by
    unfold leafBase; split
    · exact regsAt_data (by rcases dataKind with h | h | h <;> rw [h] <;> rfl) _ _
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
    have finish : Runs (do
        let memstatus ← PhysMemWrite ad n acc none (Sail.BitVec.castWidth v)
        if IsFault__2 memstatus then HandleExternalWriteAbort memstatus ad (n : Int) acc else
            pure ())
        t4 (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
          (Sail.BitVec.castWidth v) s') := by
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
    cases pair
    · cases exclusive : acc.exclusive <;>
        simp only [notAtomic, Bool.or_false, Bool.false_or, Bool.true_or, Bool.false_eq_true,
          ↓reduceIte, Bool.not_false, Bool.not_true, pure_bind, ite_self] <;>
        exact finish
    · have ordered := permitted rfl
      cases exclusive : acc.exclusive <;>
        simp only [notAtomic, Bool.false_or, Bool.true_or, ordered, ↓reduceIte,
          Bool.not_true, Bool.false_eq_true, pure_bind, ite_self] <;>
        exact finish

theorem storeSingleAligned_runV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n
    : Nat}
    (pair : Bool) (v : BitVec (n * 8)) (I : InScopeV2 s va acc c) (A : DataStoreAccV2 acc)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (permitted : pair = true → (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc true pair v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
                     (Sail.BitVec.castWidth v) s') :=
  storeSingleAlignedData_runV2 pair v I A.data A.plain.2.1 Mlse2 Mmte2 hn hq permitted hall

theorem memSet2_alignedTransfer_runV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c :
    Cfg} {n : Nat}
    (pair hi : Bool) (v : BitVec (n * 8)) (I : InScopeV2 s va acc c)
    (dataKind : DataKind acc.acctype)
    (notAtomic : acc.atomicop = false) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true) (hq : inQuantity16
        va n)
    (permitted : pair = true → (n = 8 ∨ n = 16) ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    Runs (Mem_set__2 va n acc pair hi v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n (BitVec.cast
                     (by omega) v) s') := by
  have endian : BigEndian acc.acctype = BigEndian .AccessType_GPR := by
    rcases dataKind with kind | kind | kind <;> rw [kind]
    all_goals rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [endian] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have ha : va.toNat % n = 0 := by simpa [isAligned] using hal
  have hA : IsAligned__1 va (if pair then (Int.toNatChecked ((n : Int).ediv 2) : Int) else n) = true
      := by
    cases hpair : pair
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact isAligned1_of va n (by omega) ha
    · simp only [↓reduceIte]
      rcases (permitted hpair).1 with rfl | rfl
      · exact isAligned1_of va 4 (by decide) (by omega)
      · exact isAligned1_of va 8 (by decide) (by omega)
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  rw [Mem_set__2.eq_def]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_true, hasimd, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  rw [endian]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4 (by rw [Dr]; exact I.execEL0) (by
      rw [Dr]; exact I.aarch64)
    (by rw [Dr]; exact I.noA32) (by rw [Dr]; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4.regs = false := by rw [Dr]; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4.trans (frame_bigEndState t4)
  obtain ⟨Er, Em, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have I5 := inScope_same_regs_memV2 I Er Em
  have hmem5 : memOf (LdstKit.bigEndState t4) = memOf s := by unfold memOf; rw [Em]
  have hlse5 : featureAt (LdstKit.bigEndState t4).regs .FEAT_LSE2 = true := by rw [Er]; exact M.lse2
  have hmte5 : featureAt (LdstKit.bigEndState t4).regs .FEAT_MTE2 = false := by
      rw [Er]; exact M.noMTE2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hsz : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse5]) ?_))
  · simp only [↓reduceIte]
    unfold AllInAlignedQuantity
    refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
    unfold inQuantity16 at hq
    simp only [hq, ↓reduceIte]
    refine Runs.bind (Runs.assert hsz ?_)
    have hall5 : ∀ alt ∈ (translate c (memOf (LdstKit.bigEndState t4)) (accessOf acc true) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^
            56 := by
      rw [hmem5]; exact hall
    refine (storeSingleAlignedData_runV2 pair _ I5 dataKind notAtomic hlse5 hmte5 hn hq (fun h =>
        (permitted h).2) hall5).mono fun _ s' h => ?_
    rw [hmem5, Sail.BitVec.castWidth_eq, castWidth_eq_cast (by omega)] at h
    exact StorePost.before F5 h

end IsaWitness.Std.Mem.Store
end
