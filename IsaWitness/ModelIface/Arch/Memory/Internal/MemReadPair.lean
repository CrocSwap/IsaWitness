/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Arch.Memory.Internal.ReadPlanCore
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]

/-! # Paired loads and single-quantity reads -/

namespace IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 800000

theorem unalignedDataLoadFaults_run {s t : State} {acc : AccessDescriptor}
    {va : BitVec 64} {n : Int} {c : Cfg} (I : InScope s va acc c) (A : DataLoadAcc acc)
    (M : MemPremises s) (hr : t.regs = s.regs)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = false) :
    Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u) := by
  unfold AArch64_UnalignedAccessFaults
  refine Runs.bind (runs_of_runVal (alignmentEnforced_det s I.execEL0) M.noAlignCheck hr fun _
      frame => ?_)
  have noGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by
    rcases A.data with h | h <;> rw [h] <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, noGCS, A.plain.1, A.plain.2.1, A.plain.2.2,
    I.plain.2.2.2.1, Bool.false_or, ho]
  exact Runs.pure ⟨rfl, frame⟩

theorem readAlignment {va : BitVec 64} {n : Nat} {pair aligned : Bool}
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : pair = true → n = 8 ∨ n = 16)
    (ha : isAligned va (if pair then n / 2 else n) = aligned) :
    IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = aligned :=
        by
  have hHalf : Int.toNatChecked ((n : Int).ediv 2) = n / 2 := by
    simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
  have hsize : (if pair then n / 2 else n) = 1 ∨ (if pair then n / 2 else n) = 2 ∨
      (if pair then n / 2 else n) = 4 ∨ (if pair then n / 2 else n) = 8 ∨
      (if pair then n / 2 else n) = 16 := by
    cases pair <;> simp_all <;> omega
  rw [hHalf, ← show (((if pair then n / 2 else n) : Nat) : Int) =
      (if pair then ((n / 2 : Nat) : Int) else (n : Int)) by cases pair <;> rfl]
  cases aligned
  · exact isAligned1_false va _ hsize ha
  · apply isAligned1_of
    · omega
    · unfold isAligned at ha
      simpa using ha

theorem readAlignGate {s t : State} {acc : AccessDescriptor} {va : BitVec 64}
    {n : Nat} {c : Cfg} {aligned : Bool} (I : InScope s va acc c) (A : DataLoadAcc acc)
    (M : MemPremises s) (hr : t.regs = s.regs)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) :
    Runs (if !aligned then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u) := by
  cases aligned
  · have h : (acc.acqsc || acc.acqpc || acc.relsc) = false := by
      cases ho : (acc.acqsc || acc.acqpc || acc.relsc)
      · rfl
      · exact False.elim (Bool.noConfusion (ordered ho))
    exact unalignedDataLoadFaults_run I A M hr h
  · exact Runs.pure ⟨rfl, Frame.refl t⟩

theorem memRead2_quantity_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat} {hi pair aligned : Bool} (I : InScope s va acc c) (A : DataLoadAcc acc)
    (M : MemPremises s) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hp : pair = true → n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (ha : isAligned va (if pair then n / 2 else n) = aligned)
    (hv : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) :
    Runs (Mem_read__2 va n acc pair hi) s
      (fun v u => ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n v u) := by
  have hA := readAlignment hn hp ha
  have hnv : (acc.acctype == .AccessType_NV2) = false := by
    rcases A.data with h | h <;> rw [h] <;> rfl
  have p : LdstKit.BigEnd.bigEndPre s.regs := ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
  have hbe : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at hle
    rw [LdstKit.BigEnd.bigEndian_run' _ hnv s p] at hle
    exact Option.some.inj hle
  unfold Mem_read__2
  dsimp only
  simp only [hA, hv, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label _ f1 =>
    Runs.frameOk (FrameOk.undefConstraint label) fun _ _ f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label _ f3 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun _ _ f4 => ?_))
  have preFrame := ((f1.trans f2).trans f3).trans f4
  refine Runs.bind ((readAlignGate I A M preFrame.1 ordered).mono fun _ t gate => ?_)
  obtain ⟨rfl, gateFrame⟩ := gate
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have frame := preFrame.trans gateFrame
  have It := inScope_same_regs_mem I frame.1 frame.2.1
  have hm : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
  have lse : featureAt t.regs .FEAT_LSE2 = true := frame.1 ▸ M.lse2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, lse]) ?_)))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
  rw [show (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = true
      from hq]
  simp only [↓reduceIte]
  have good : ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome := by
    rw [hm, frame.2.1]
    exact hall
  have Mt : MemPremises t :=
    ⟨frame.1 ▸ M.lse2, frame.1 ▸ M.noMTE2,
      (runVal_regs (alignmentEnforced_det s I.execEL0) frame.1).trans M.noAlignCheck⟩
  refine runs_map ((readSingleChunk_run aligned pair It A Mt hn hp hq good ordered).mono
    fun value u post => ?_)
  rw [hm] at post
  have post := ReadPost.before frame post
  obtain ⟨-, -, -, -, -, -, -, hr, -⟩ := id post
  have be : LdstKit.BigEnd.bigEnd0 u.regs = false := by rw [hr]; exact hbe
  refine Runs.bind ⟨_, _, LdstKit.BigEnd.bigEndian_run' _ hnv u (hr ▸ p), ?_⟩
  simp only [be, Bool.false_eq_true, ↓reduceIte]
  exact Runs.pure (ReadPost.cast (ReadPost.cast (ReadPost.after post (frame_bigEndState u))))


theorem dataLoad_access {acc : AccessDescriptor} (A : DataLoadAcc acc) (aligned : Bool) :
    accessOf acc aligned = { fetch := false, read := true, write := false, aligned := aligned } :=
        by
  unfold accessOf
  rw [A.read, A.write]
  rcases A.data with h | h <;> rw [h] <;> rfl

theorem readQuantity_plan {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat} {hi pair aligned : Bool} {plan : List (Nat × Option LeafUpdate)}
    (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : pair = true → n = 8 ∨ n = 16)
    (hq : inQuantity16 va n) (ha : isAligned va (if pair then n / 2 else n) = aligned)
    (halign : aligned = false → isAligned va n = false)
    (hv : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hplan : readPlan s va n = some plan) (hok : PlanOk s va acc n plan)
    (hpres : ∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) :
    ∃ v u, Mem_read__2 va n acc pair hi s = .ok v u ∧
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
  have align_eq : translate c (memOf s) (accessOf acc aligned) va = translate c (memOf s) access va
      := by
    rw [dataLoad_access A]
    cases hb : isAligned va n
    · simpa only [access, hb] using
        translate_aligned_irrel c (memOf s) false true false va base aligned
          (by simpa only [access, hb] using first)
    · have ha' : aligned = true := by
        cases aligned
        · have := halign rfl
          simp_all
        · rfl
      simp only [ha', access, hb]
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
  have good : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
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
    memRead2_quantity_run I A M hn hp hq ha hv hle good ordered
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


theorem readHalf_eq (n : Nat) : readHalf n = n / 2 := by
  unfold readHalf
  simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]
  omega

theorem readSecond_quantity {va : BitVec 64} {n : Nat}
    (hn : n = 8 ∨ n = 16) (ha : isAligned va (n / 2) = true) :
    inQuantity16 (Sail.BitVec.addInt va (readHalf n : Int)) (readHalf n) := by
  have hal : va.toNat % (n / 2) = 0 := by unfold isAligned at ha; simpa using ha
  apply inQuantity16_of _ (by rw [readHalf_eq]; omega)
  rw [addInt_natCast, BitVec.toNat_add, readHalf_eq]
  rcases hn with rfl | rfl <;> simp at hal ⊢ <;> omega

theorem memRead2_alignedPairCross_run {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (hn : n = 8 ∨ n = 16) (ha : isAligned va (n / 2) = true) (hnq : ¬ inQuantity16 va n)
    (hv : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (good1 : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < readHalf n, isMMIO (pa + i) = false) ∧
        pa + readHalf n ≤ 2 ^ 56 ∧ ∀ i < readHalf n, ((applyUpdate c.ee s.mem alt.update).get? (pa +
            i)).isSome)
    (good2 : ∀ low middle,
      ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low middle →
      InScope middle (Sail.BitVec.addInt va (readHalf n : Int)) acc c ∧
      (∀ alt ∈ (translate c (memOf middle) (accessOf acc true)
          (Sail.BitVec.addInt va (readHalf n : Int))).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < readHalf n, isMMIO (pa + i) = false) ∧
          pa + readHalf n ≤ 2 ^ 56 ∧
          ∀ i < readHalf n, ((applyUpdate c.ee middle.mem alt.update).get? (pa + i)).isSome)) :
    Runs (Mem_read__2 va n acc true false) s (fun value exit =>
      ∃ low high middle,
        ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low middle ∧
        ReadPost middle (translate c (memOf middle) (accessOf acc true)
            (Sail.BitVec.addInt va (readHalf n : Int))) c.ee (readHalf n) high exit ∧
        value = Sail.BitVec.castWidth (high +++ low)) := by
  have hA := readAlignment (va := va) (n := n) (pair := true) (aligned := true)
    (by omega) (fun _ => hn) ha
  change IsAligned__1 va (readHalf n : Int) = true at hA
  have ha' : va.toNat % (n / 2) = 0 := by unfold isAligned at ha; simpa using ha
  have hq1 : inQuantity16 va (readHalf n) := by
    apply inQuantity16_of _ (by rw [readHalf_eq]; omega)
    rw [readHalf_eq]
    rcases hn with rfl | rfl <;> omega
  have hq2 := readSecond_quantity hn ha
  have hsz : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 :=
      by
    rw [readHalf_eq]; omega
  have hnv : (acc.acctype == .AccessType_NV2) = false := by
    rcases A.data with h | h <;> rw [h] <;> rfl
  have p : LdstKit.BigEnd.bigEndPre s.regs := ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
  have hbe : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at hle
    rw [LdstKit.BigEnd.bigEndian_run' _ hnv s p] at hle
    exact Option.some.inj hle
  have quantityFalse :
      (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false :=
          by
    unfold inQuantity16 at hnq
    simpa using hnq
  unfold Mem_read__2
  dsimp only
  simp only [hA, hv, Bool.false_eq_true, Bool.not_true, ↓reduceIte, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label _ f1 =>
    Runs.frameOk (FrameOk.undefConstraint label) fun _ _ f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label _ f3 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun _ t f4 => ?_))
  have preFrame := ((f1.trans f2).trans f3).trans f4
  have lse : featureAt t.regs .FEAT_LSE2 = true := preFrame.1 ▸ M.lse2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, lse]) ?_)))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
  simp only [quantityFalse, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
  refine Runs.bind (Runs.assert (by rcases hn with rfl | rfl <;> decide) ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label _ f5 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun _ _ f6 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun label _ f7 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt label _)) fun _ begin f8 => ?_))
  have preFrame := (((preFrame.trans f5).trans f6).trans f7).trans f8
  refine Runs.bind (Runs.bind (Runs.ofOk (v := featureAt begin.regs .FEAT_LRCPC3)
    (by unfold HaveLRCPC3Ext; rw [Exception.isFeatureImplemented_run]) (Runs.pure ?_)))
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have startScope := inScope_same_regs_mem I preFrame.1 preFrame.2.1
  have startMem : memOf begin = memOf s := by unfold memOf; rw [preFrame.2.1]
  have startPremises : MemPremises begin :=
    ⟨preFrame.1 ▸ M.lse2, preFrame.1 ▸ M.noMTE2,
      (runVal_regs (alignmentEnforced_det s I.execEL0) preFrame.1).trans M.noAlignCheck⟩
  have startGood : ∀ alt ∈ (translate c (memOf begin) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < readHalf n, isMMIO (pa + i) = false) ∧
        pa + readHalf n ≤ 2 ^ 56 ∧ ∀ i < readHalf n, ((applyUpdate c.ee begin.mem alt.update).get?
            (pa + i)).isSome := by
    rw [startMem, preFrame.2.1]
    exact good1
  unfold AArch64_MemSingle_read
  simp only [Sail.BitVec.castWidth_eq]
  refine Runs.bind (Runs.bind (runs_map (runs_map
    ((readSingleChunk_run true false startScope A startPremises hsz (by simp) hq1
      startGood (fun _ => rfl)).mono fun lo middle post1 => ?_))))
  rw [startMem] at post1
  have post1 := ReadPost.before preFrame post1
  obtain ⟨scope2, ready2⟩ := good2 lo middle post1
  obtain ⟨-, -, -, -, -, -, -, regs1, -⟩ := id post1
  have midPremises : MemPremises middle :=
    ⟨regs1 ▸ M.lse2, regs1 ▸ M.noMTE2,
      (runVal_regs (alignmentEnforced_det s I.execEL0) regs1).trans M.noAlignCheck⟩
  refine Runs.bind (runs_map (runs_map
    ((readSingleChunk_run true false scope2 A midPremises hsz (by simp) hq2
      ready2 (fun _ => rfl)).mono fun hi exit post2 => ?_)))
  obtain ⟨-, -, -, -, -, -, -, regs2, -⟩ := id post2
  have regs := regs2.trans regs1
  have be : LdstKit.BigEnd.bigEnd0 exit.regs = false := by rw [regs]; exact hbe
  simp only [Sail.BitVec.castWidth_eq]
  refine Runs.pure (Runs.pure ?_)
  refine Runs.bind ⟨_, _, LdstKit.BigEnd.bigEndian_run' _ hnv exit (regs ▸ p), ?_⟩
  simp only [be, Bool.false_eq_true, ↓reduceIte]
  refine Runs.pure ⟨lo, hi, middle, post1, ReadPost.after post2 (frame_bigEndState exit), ?_⟩
  rcases hn with rfl | rfl <;> first | rfl | simp [Sail.BitVec.castWidth]


theorem readPairAlignment {va : BitVec 64} {n : Nat}
    (hn : n = 8 ∨ n = 16) (h : isAligned va n = true) :
    isAligned va (n / 2) = true := by
  unfold isAligned at *
  simp only [beq_iff_eq] at h ⊢
  rcases hn with rfl | rfl <;> omega

theorem read_noASIMDHalves {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (A : DataLoadAcc acc)
    (h : ¬ (acc.acctype = AccessType.AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0)) :
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
  rcases A.data with hg | ha
  · rw [hg]; rfl
  · by_cases h8 : va.toNat % 8 = 0
    · have hn : n ≠ 16 := fun hn => h ⟨ha, hn, h8⟩
      rw [ha]
      simp [hn]
    · have h8' : isAligned va 8 = false := by simp [isAligned, h8]
      have hs := isAligned1_false va 8 (by decide) h8'
      have hs' : IsAligned__1 va 8 = false := hs
      simp [hs']

end IsaWitness.Std.Mem.Store
