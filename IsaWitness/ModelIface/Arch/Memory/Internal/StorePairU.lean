module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreCross

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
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
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! # Store package S2e: pair stores not aligned to their half size -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 400000

/-- An unaligned single access ignores `ispair`: the model reads it only when the access is aligned.
  -/
theorem memSingle_unaligned_ispair (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (ip : Bool)
    (v : BitVec (n * 8)) :
    AArch64_MemSingle_set__1 va n acc false ip v = AArch64_MemSingle_set__1 va n acc false false v
        := by
  cases ip
  · rfl
  · unfold AArch64_MemSingle_set__1
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]

theorem memSet2_unalignedPairQ_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat}
    (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = false) (hq : inQuantity16 va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc false) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    Runs (Mem_set__2 va n acc true hi v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc false) va) c.ee n (BitVec.cast
                     (by omega) v) s') := by
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hKn : (Int.toNatChecked ((n : Int).ediv 2)) = n / 2 := by
    simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
  have hA : IsAligned__1 va (((Int.toNatChecked ((n : Int).ediv 2)) : Nat) : Int) = false := by
    rw [hKn]; exact isAligned1_false va (n / 2) (by omega) hal2
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_false, hasimd, Bool.false_and, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  refine Runs.bind ((unalignedFaults_run I A M Dr).mono fun b t4' h4 => ?_)
  obtain ⟨rfl, f4'⟩ := h4
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have F4' := F4.trans f4'
  obtain ⟨Dr', -, -, -, -, -, -⟩ := F4'.trans (Frame.refl _)
  rw [A.be]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4' (by rw [Dr']; exact I.execEL0) (by
      rw [Dr']; exact I.aarch64)
    (by rw [Dr']; exact I.noA32) (by rw [Dr']; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4'.regs = false := by rw [Dr']; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4'.trans (frame_bigEndState t4')
  obtain ⟨Er, Em, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have I5 := inScope_same_regs_mem I Er Em
  have hmem5 : memOf (LdstKit.bigEndState t4') = memOf s := by unfold memOf; rw [Em]
  have hlse5 : featureAt (LdstKit.bigEndState t4').regs .FEAT_LSE2 = true := by
      rw [Er]; exact M.lse2
  have hmte5 : featureAt (LdstKit.bigEndState t4').regs .FEAT_MTE2 = false := by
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
    have hall5 : ∀ alt ∈ (translate c (memOf (LdstKit.bigEndState t4')) (accessOf acc false)
        va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^
            56 := by
      rw [hmem5]; exact hall
    rw [memSingle_unaligned_ispair]
    refine (storeSingle_run false _ I5 A hlse5 hmte5 hn hq hall5).mono fun _ s' h => ?_
    rw [hmem5, Sail.BitVec.castWidth_eq, castWidth_eq_cast (by omega)] at h
    exact StorePost.before F5 h

/-- `StoreGPR` for a pair store (`STP`) not aligned to its half size, inside one aligned 16-byte
quantity: one
single, non-atomic access (the model reads `ispair` only for aligned accesses). -/
theorem storeGPR_pairUQ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (hi : Bool)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = false) (hq : inQuantity16 va n)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    ∃ s', Mem_set__2 va n acc true hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hal : isAligned va n = false := by
    cases h : isAligned va n
    · rfl
    · unfold isAligned at h hal2
      simp only [beq_iff_eq] at h
      simp only [beq_eq_false_iff_ne] at hal2
      exfalso; apply hal2
      rcases hn8 with rfl | rfl <;> omega
  have hacc : accessOf acc false =
      { fetch := false, read := false, write := true, aligned := false } := by
    unfold accessOf; rw [A.read, A.write]; rcases A.gpr with h | h <;> rw [h] <;> rfl
  have hreads : ∀ m x, (translate c m (accessOf acc false) x).reads = (translate c m (accessOf acc
      true) x).reads :=
    fun m x => reads_acc_irrel c m _ _ x rfl
  have hn1 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  have hq' := inQuantity16_toNat hq hn1 (by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide)
  unfold writePlan at hplan
  rw [hal] at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) false = some (plan.getD i (0, none)) := by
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
    obtain ⟨cfgi, oki⟩ := translateLaneQ s va c _ I.cfg pa0 u0 hp0 i (by omega)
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
  have hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc false) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56
          := by
    intro alt halt
    rw [hacc, alternatives, List.mem_singleton] at halt
    subst halt
    refine ⟨pa0, attrs, nG, gp, rfl, fun i hi => hmmio (pa0 + i, u0) (hmemP i hi), ?_⟩
    have := hwrapP (pa0 + (n - 1), u0) (hmemP (n - 1) (by omega))
    simp only at this
    omega
  obtain ⟨u, s', hrun, post⟩ := memSet2_unalignedPairQ_run hi v I A M hn8 hal2 hq hle hall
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
    rw [← hacc, hreads] at hin
    have hd := hdesc 0 hn1 c (by
        rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va]; exact I.cfg)
      uu.addr (by rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va]; exact hin) j hj
      (pa0 + i, u0) (hmemP i hi)
    exact hd heq.symm
  refine ⟨s', hrun, ?_, by rw [hregs], fun x => cfgAt_regs_only s s' x hregs, ?_, hc, hy, ho⟩
  · intro l
    have h := CallFootprintFrames.memSet2_outside va n acc true hi v s
    rw [hrun] at h
    exact congrFun h l
  · rw [hmem, hplanEq]
    exact (planFold c.ee s.mem pa0 u0 n hn1 _ hout).symm

/-- `Mem_set__2` for a pair store not aligned to its half size that crosses a 16-byte boundary: the
first byte, the
`DEVPAGE2` choice, then bytes `1 .. n-1`, each translated in the memory the earlier bytes left. -/
theorem memSet2_crossPair_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = false) (hnq : ¬ inQuantity16 va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (P : Nat → Nat × Option LeafUpdate) (B : Nat → BitVec 8)
    (hB : ∀ j, B j = (Sail.BitVec.castWidth (m := 8 * n) v).extractLsb' (8 * j) 8)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hP : ∀ i < n, okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64 i)) =
        some (P i))
    (hD : ∀ k < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)).reads,
        ∀ j < 8,
      ∀ i < n, (P i).1 ≠ a + j)
    (hmm : ∀ i < n, isMMIO (P i).1 = false) (hwr : ∀ i < n, (P i).1 + 1 ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    Runs (Mem_set__2 va n acc true false v) s
      (fun _ s' =>
          s'.mem = pf c.ee P B s.mem n ∧ s'.regs = s.regs ∧ s'.choiceState = s.choiceState ∧
        s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput) := by
  have hn' : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have hKn : (Int.toNatChecked ((n : Int).ediv 2)) = n / 2 := by
    simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
  have hA : IsAligned__1 va (((Int.toNatChecked ((n : Int).ediv 2)) : Nat) : Int) = false := by
    rw [hKn]; exact isAligned1_false va (n / 2) (by omega) hal2
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_false, hasimd, Bool.false_and, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  refine Runs.bind ((unalignedFaults_run I A M Dr).mono fun b t4' h4 => ?_)
  obtain ⟨rfl, f4'⟩ := h4
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have F4' := F4.trans f4'
  obtain ⟨Dr', -, -, -, -, -, -⟩ := F4'.trans (Frame.refl _)
  rw [A.be]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4' (by rw [Dr']; exact I.execEL0) (by
      rw [Dr']; exact I.aarch64)
    (by rw [Dr']; exact I.noA32) (by rw [Dr']; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4'.regs = false := by rw [Dr']; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4'.trans (frame_bigEndState t4')
  obtain ⟨Er, -, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have hlse5 : featureAt (LdstKit.bigEndState t4').regs .FEAT_LSE2 = true := by
      rw [Er]; exact M.lse2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse5]) ?_))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
  have hq' : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) =
      false := by
    unfold inQuantity16 at hnq; simpa using hnq
  simp only [hq', Bool.false_eq_true, ↓reduceIte, Bool.false_and, hA]
  refine Runs.bind (Runs.assert (by rcases hn with rfl | rfl <;> decide) ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l5 t5 f5 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t6 f6 => ?_)))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l7 t7 f7 =>
    runs_map (Runs.frameOk (FrameOk.undefBV _ _) fun _ t8 f8 => ?_)))
  have F8 := F5.trans (((f5.trans f6).trans f7).trans f8)
  obtain ⟨Gr, Gm, -, Gc, Gy, Go, -⟩ := F8.trans (Frame.refl _)
  refine Runs.bind ⟨false, t8, by
    simp only [HaveLRCPC3Ext, Bind.bind, EStateM.bind, Exception.isFeatureImplemented_run,
        Pure.pure, EStateM.pure,
      Bool.and_false, Bool.false_and, Bool.and_true], ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- byte 0
  have R0 := cross_byte_run s c acc A M va n P B hsame hP hD hmm hwr 0 (by omega) false
    (Sail.BitVec.extractLsb v 7 0) (by rw [hB, ← byte_eq v 0]; rfl) t8 (by rw [Gm]; rfl) Gr
  rw [BitVec.add_zero] at R0
  refine Runs.bind (R0.mono fun _ t9 h9 => ?_)
  obtain ⟨m9, r9, c9, y9, o9⟩ := h9
  obtain ⟨dv, hdv⟩ := devpage2_run t9
  refine Runs.bind ⟨_, _, hdv, ?_⟩
  refine Runs.bind (Runs.assert (by split <;> rfl) ?_)
  refine Runs.bind ((runs_forIn_boundsFrom 1 (n - 1) _
    (fun (i : Nat) (_ : Unit) (t : State) => t.mem = pf c.ee P B s.mem i ∧ t.regs = s.regs ∧
      t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput)
    ?step () (bumpState 1195 t9) ⟨m9, r9.trans Gr, c9.trans Gc, y9.trans Gy, o9.trans Go⟩ ?hr).mono
      fun _ tf hf => Runs.pure ?fin)
  case hr => simp [RangeFold.boundsFrom]; omega
  case fin =>
    rw [show 1 + (n - 1) = n by omega] at hf
    exact hf
  case step =>
    intro i h1 h2 b t hI
    obtain ⟨hm, hr, hc, hy, ho⟩ := hI
    try dsimp only
    simp only [addInt_natCast]
    refine Runs.bind ((cross_byte_run s c acc A M va n P B hsame hP hD hmm hwr i (by omega) _ _
      (by rw [hB]; exact byte_eq v i) t hm hr).mono fun _ t' h => ?_)
    obtain ⟨m', r', c', y', o'⟩ := h
    exact Runs.pure ⟨(), rfl, m', r'.trans hr, c'.trans hc, y'.trans hy, o'.trans ho⟩

/-- `StoreGPR` for a pair store (`STP`, low half first) not aligned to its half size that crosses a
16-byte
boundary: the model's per-byte path, as for a single store (`storeGPRCross_holds`). Every byte is
under `va`'s
configuration. -/
theorem storeGPR_pairUX (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn8 : n = 8 ∨ n = 16) (hal2 : isAligned va (n / 2) = false) (hnq : ¬ inQuantity16 va n)
    (hsame : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    ∃ s', Mem_set__2 va n acc true false v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
          := by
  have hal : isAligned va n = false := by
    cases h : isAligned va n
    · rfl
    · unfold isAligned at h hal2
      simp only [beq_iff_eq] at h
      simp only [beq_eq_false_iff_ne] at hal2
      exfalso; apply hal2
      rcases hn8 with rfl | rfl <;> omega
  have hacc : accessOf acc false =
      { fetch := false, read := false, write := true, aligned := false } := by
    unfold accessOf; rw [A.read, A.write]; rcases A.gpr with h | h <;> rw [h] <;> rfl
  unfold writePlan at hplan
  rw [hal] at hplan
  have hlen : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  let P : Nat → Nat × Option LeafUpdate := fun i => plan.getD i (0, none)
  have hpl : ∀ i < n, writeAt? s (va + BitVec.ofNat 64 i) false = some (P i) := by
    intro i hi
    have := mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
    simp only [P, List.getD_eq_getElem?_getD]
    simpa using this
  have hP : ∀ i < n, okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64 i))
      = some (P i) := by
    intro i hi
    have h := hpl i hi
    unfold writeAt? at h
    simp only [(hsame i hi).cfg, Option.bind_eq_bind, Option.bind_some] at h
    rw [hacc]; exact h
  have hmemP : ∀ i < n, P i ∈ plan := fun i hi => by
    show plan.getD i (0, none) ∈ plan
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hD : ∀ k < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64
      k)).reads, ∀ j < 8,
      ∀ i < n, (P i).1 ≠ a + j :=
    fun k hk a ha j hj i hi => hdesc k hk c (hsame k hk).cfg a ha j hj (P i) (hmemP i hi)
  let B : Nat → BitVec 8 := fun j => (Sail.BitVec.castWidth (m := 8 * n) v).extractLsb' (8 * j) 8
  obtain ⟨u, s', hrun, hmem', hregs, hc, hy, ho⟩ :=
    memSet2_crossPair_run v I A M hn8 hal2 hnq hle P B (fun _ => rfl) hsame hP hD
      (fun i hi => hmmio _ (hmemP i hi)) (fun i hi => hwrapP _ (hmemP i hi))
  cases u
  refine ⟨s', hrun, ?_, by rw [hregs], fun x => cfgAt_regs_only s s' x hregs, ?_, hc, hy, ho⟩
  · intro l
    have h := CallFootprintFrames.memSet2_outside va n acc true false v s
    rw [hrun] at h
    exact congrFun h l
  · have hplanEq : plan = (List.range n).map P := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, P, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, Option.getD_some]
    have hz : ((List.range n).map P).zipIdx = (List.range n).map (fun i => (P i, i)) := by
      apply List.ext_getElem <;> simp
    rw [hmem', hplanEq, hz, List.foldl_map]
    unfold pf
    apply foldl_congr_mem
    intro m i _
    simp only [B, castWidth_eq_cast (by omega : n * 8 = 8 * n)]

end IsaWitness.Std.Mem.Store
