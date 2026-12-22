module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreLocal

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

/-! # Store package S2c: unaligned stores inside one 16-byte quantity -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 400000

/-- A deterministic query whose value at `s` is known runs, from any state with `s`'s registers, to
that value
changing only the oracle counters. -/
theorem runs_of_runVal {α : Type} {m : SailM α} {s u : State} {v : α} (det : DetH m m s (fun x y =>
    x = y))
    (hv : runVal m s = some v) (hu : u.regs = s.regs) {P : α → State → Prop}
    (k : ∀ u', Frame u u' → P v u') : Runs m u P := by
  rcases det u s hu rfl with ⟨a, u1, b, v1, h1, h2, f1, -, hab⟩ | ⟨e, u1, e', u2, h1, h2⟩
  · simp only [runVal, h2, Option.some.injEq] at hv
    subst hab hv
    exact ⟨a, u1, h1, k u1 f1⟩
  · simp only [runVal, h2, reduceCtorEq] at hv

theorem DetH.readRegV {α : Type} (r : RegisterRef Regs α) (s0 : State) :
    DetH (PreSail.readReg r : SailM α) (PreSail.readReg r) s0 (fun a b => a = b ∧ a = r.get s0.regs)
        :=
  fun t t' ht ht' => by
    rcases DetH.readReg r (s0 := s0) t t' ht ht' with ⟨v, u, v', u', h1, h2, g, g',
        e⟩ | ⟨e, u, e', u', h1, h2⟩
    · refine .inl ⟨v, u, v', u', h1, h2, g, g', e, ?_⟩
      have h0 : (PreSail.readReg r : SailM α) t = .ok (r.get t.regs) t := by
        simp only [PreSail.readReg, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get,
            EStateM.get, Pure.pure,
          EStateM.pure]
      rw [h0] at h1
      cases h1
      rw [ht]
    · have h0 : (PreSail.readReg r : SailM α) t = .ok (r.get t.regs) t := by
        simp only [PreSail.readReg, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get,
            EStateM.get, Pure.pure,
          EStateM.pure]
      rw [h0] at h1
      cases h1

theorem alignmentEnforced_det (s0 : State) (hel : s0.regs.PSTATE.EL = 0#2) :
    DetH (AlignmentEnforced ()) (AlignmentEnforced ()) s0 (fun x y => x = y) := by
  unfold AlignmentEnforced
  refine DetH.bind (DetH.readRegV _ s0) fun p p' hp => ?_
  obtain ⟨rfl, hp⟩ := hp
  have hpe : p.EL = EL0 := by rw [hp]; exact hel
  rw [hpe]
  -- v10 Translate.Internal.L2.TopFrame.regime0_det, local here (Translate L2 cone not landed)
  have regime0_det (s0 : State) :
      DetH (TranslationRegime EL0) (TranslationRegime EL0) s0 (fun a b => a = b) := by
    unfold TranslationRegime; det_tac
  refine DetH.bind (regime0_det s0) fun r r' e => ?_
  subst e
  det_tac

/-- A plain EL0 GPR store never takes an alignment fault when alignment checking is off. -/
theorem unalignedFaults_run {s u : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Int} {c :
    Cfg}
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s) (hu : u.regs = s.regs) :
    Runs (AArch64_UnalignedAccessFaults acc va n) u (fun b u' => b = false ∧ Frame u u') := by
  unfold AArch64_UnalignedAccessFaults
  refine Runs.bind (runs_of_runVal (alignmentEnforced_det s I.execEL0) M.noAlignCheck hu fun u1
      f1 => ?_)
  have hg : (acc.acctype == AccessType.AccessType_GCS) = false := by
      rcases A.gpr with h | h <;> rw [h] <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, hg, A.plain.1, A.plain.2.1, A.plain.2.2.1,
      A.plain.2.2.2.1,
    A.plain.2.2.2.2.1, A.plain.2.2.2.2.2, I.plain.2.2.2.1, Bool.or_false]
  exact Runs.pure ⟨rfl, f1⟩

theorem alignBits_toNat_n (x : BitVec 64) (n : Nat) (hn : 0 < n) :
    (Align_bits x (n : Int)).toNat = x.toNat / n * n := by
  unfold Align_bits Align_int Slice_int get_slice_int fdiv_int
  simp [Sail.BitVec.toNatInt]
  have hlt := x.isLt
  have hle : x.toNat / n * n ≤ x.toNat := Nat.div_mul_le_self _ _
  rw [if_neg (fun h => by have : ¬ ((x.toNat : Int) < 0) := by omega
                          simp_all), if_neg (by omega),
    (show ((x.toNat : Int) / (n : Int)) * (n : Int) = ((x.toNat / n * n : Nat) : Int) by
        push_cast; rfl),
    Int.emod_eq_of_lt (by omega) (by show ((x.toNat / n * n : Nat) : Int) < 2 ^ (64 + 1); omega),
    Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

theorem isAligned1_false (va : BitVec 64) (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (h : isAligned va n = false) : IsAligned__1 va (n : Int) = false := by
  unfold IsAligned__1
  rw [beq_eq_false_iff_ne]
  intro he
  have := congrArg BitVec.toNat he
  have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [alignBits_toNat_n va n hn0] at this
  unfold isAligned at h
  simp only [beq_eq_false_iff_ne] at h
  apply h
  have := Nat.mod_add_div va.toNat n
  rw [Nat.mul_comm] at this
  omega

theorem memSet2_unalignedQ_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = false) (hq : inQuantity16
        va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc false) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    Runs (Mem_set__2 va n acc false hi v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc false) va) c.ee n (BitVec.cast
                     (by omega) v) s') := by
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have hA : IsAligned__1 va (n : Int) = false := isAligned1_false va n hn hal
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
    refine (storeSingle_run false _ I5 A hlse5 hmte5 hn hq hall5).mono fun _ s' h => ?_
    rw [hmem5, Sail.BitVec.castWidth_eq, castWidth_eq_cast (by omega)] at h
    exact StorePost.before F5 h

/-- An unaligned store inside one quantity preserves all registers. -/
theorem storeUnalignedQ_regs (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (hi : Bool) (v : BitVec (n * 8)) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = false)
    (hq : inQuantity16 va n)
    (hplan : writePlan s va n = some plan)
    (hmmio : ∀ p ∈ plan, isMMIO p.1 = false) (hwrapP : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (hdesc : ∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    ∃ s', Mem_set__2 va n acc false hi v s = .ok () s' ∧ s'.regs = s.regs ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput := by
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
  obtain ⟨u, s', hrun, post⟩ := memSet2_unalignedQ_run hi v I A M hn hal hq hle hall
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
  refine ⟨s', hrun, hregs, ?_, hc, hy, ho⟩
  · rw [hmem, hplanEq]
    exact (planFold c.ee s.mem pa0 u0 n hn1 _ hout).symm

/-- S2c holds. -/
theorem storeGPRUnalignedQ_holds : StoreGPRUnalignedQ := by
  intro s va acc n hi v c plan I A M hn hal hq hplan hmmio hwrapP hdesc hle hv
  obtain ⟨s', hrun, hregs, hmem, rest⟩ :=
    storeUnalignedQ_regs s va acc n hi v c plan I A M hn hal hq hplan hmmio hwrapP hdesc hle hv
  refine ⟨s', hrun, ?_, by rw [hregs], fun x => cfgAt_regs_only s s' x hregs, hmem, rest⟩
  intro l
  have h := CallFootprintFrames.memSet2_outside va n acc false hi v s
  rw [hrun] at h
  exact congrFun h l

end IsaWitness.Std.Mem.Store
