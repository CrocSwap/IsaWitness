/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.MemReadP
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.MemSet2
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpProj
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Translate.Internal.S1Walk
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.DecodeLocal
public import IsaWitness.ModelIface.Arch.Translate.Internal.Arith
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.AccTTW
public import IsaWitness.ModelIface.Arch.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.CAS
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageLoopBodies
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsUpd
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.CAS
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageTail
public import IsaWitness.ModelIface.Arch.Fetch.FetchStmt
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Arch.Fetch.V22
public import IsaWitness.ModelIface.Arch.Fetch.FetchWordCfg
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.LoadStore.Pair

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

/-! # Proofs of the store package (S1 first) -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

theorem StoreAcc.kindT {acc : AccessDescriptor} (A : StoreAcc acc) :
    acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH ∨
      acc.acctype = AccessType.AccessType_ASIMD :=
  A.gpr.elim Or.inl (fun h => Or.inr (Or.inr h))

theorem StoreAcc.be {acc : AccessDescriptor} (A : StoreAcc acc) :
    BigEndian acc.acctype = BigEndian .AccessType_GPR := by
  rcases A.gpr with h | h <;> rw [h]
  rfl

set_option maxHeartbeats 400000

theorem Runs.ofOk {α : Type} {m : SailM α} {s : State} {v : α} {P : α → State → Prop} (h : m s = .ok
    v s)
    (k : P v s) : Runs m s P := ⟨v, s, h, k⟩

/-- A state-changing inclusive Sail loop over `0 .. n-1`, by an invariant indexed by the iteration
  count. -/
theorem runs_forIn_bounds {β : Type} (n : Nat) (body : Int → β → SailM (ForInStep β))
    (Inv : Nat → β → State → Prop)
    (hstep : ∀ (i : Nat), i < n → ∀ b t, Inv i b t →
      Runs (body i b) t (fun r t' => ∃ b', r = .yield b' ∧ Inv (i + 1) b' t'))
    (init : β) (s : State) (h0 : Inv 0 init s) {r : IntRange} (hr : r = RangeFold.bounds n) :
    Runs (forIn (m := SailM) r init body) s (fun b t => Inv n b t) := by
  subst hr
  have aux (remaining start : Nat) (h : start + remaining = n) (b : β) (t : State)
      (modular : (↑start - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0) (hI : Inv
          start b t) :
      Runs (IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ b => body i b) b start modular) t
        (fun b t => Inv n b t) := by
    induction remaining generalizing start b t with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.bounds n := by rw [RangeFold.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      have atEnd : start = n := by omega
      subst atEnd
      exact Runs.pure hI
    | succ k ih =>
      have inside : start < n := by omega
      have mem : (start : Int) ∈ RangeFold.bounds n := RangeFold.mem_bounds.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
      refine Runs.bind ((hstep start inside b t hI).mono fun r t' h => ?_)
      obtain ⟨b', rfl, hI'⟩ := h
      exact ih (start + 1) (by omega) b' t' (by simp [RangeFold.bounds]) hI'
  exact aux n 0 (Nat.zero_add n) init s (by simp [RangeFold.bounds]) h0

/-- Writing a list of bytes one at a time inserts them in order. -/
theorem forM_writeByte (l : List (Nat × BitVec 8)) (t : State) :
    (List.forM l (fun (p : Nat × BitVec 8) => (PreSail.writeByte p.1 p.2 : SailM PUnit))) t =
      .ok PUnit.unit { t with mem := l.foldl (fun m p => m.insert p.1 p.2) t.mem } := by
  induction l generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forM_cons, List.foldl_cons]
    show EStateM.bind (PreSail.writeByte x.1 x.2) (fun _ => List.forM xs _) t = _
    simp only [EStateM.bind, PreSail.writeByte, modify, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet]
    exact ih _

theorem sailMemWrite_run {n : Nat} (req : Mem_write_request n 64 (BitVec 56) (Option
    TranslationInfo)
    arm_acc_type) (v : BitVec (8 * n)) (hv : req.value = some v) (t : State) :
    (PreSail.sail_mem_write req : SailM (Sail.Result (Option Bool) Fault)) t = .ok (Sail.Result.Ok
        (some true))
      { t with events := t.events.push (.memWrite req.pa.toNat n (req.va.map (·.toNat))
                 req.access_kind req.value
          req.tag),
               mem := (List.ofFn fun i : Fin n =>
                   (req.pa.toNat + i.val, v.extractLsb' (8 * i.val) 8)).foldl
                 (fun m p => m.insert p.1 p.2) t.mem } := by
  unfold PreSail.sail_mem_write
  rw [hv]
  simp only [bind, EStateM.bind, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet,
    PreSail.writeBytes, pure, EStateM.pure]
  rw [forM_writeByte]

/-- `PhysMemWrite` outside the model's MMIO pages: a little-endian byte store and one `memWrite`
  event. -/
theorem physMemWrite_run (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor) (data : BitVec
    (8 * n))
    (t : State)
    (hG : ((n == 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false) :
    Runs (PhysMemWrite ad n acc none data) t (fun st t' => IsFault__2 st = false ∧
      t'.mem = storeBytes t.mem ad.paddress.address.toNat data ∧ t'.regs = t.regs ∧
      t'.choiceState = t.choiceState ∧ t'.cycleCount = t.cycleCount ∧ t'.sailOutput = t.sailOutput ∧
      t'.tags = t.tags ∧ ∃ e, t'.events = t.events.push e ∧ memAccesses [e] = [(true,
          ad.paddress.address.toNat, n)]) := by
  unfold PhysMemWrite
  dsimp only
  refine Runs.ite (fun hc => absurd (hG.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  refine Runs.ite (fun hc => absurd (hU.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  refine Runs.bind ⟨_, _, sailMemWrite_run _ _ rfl t, ?_⟩
  refine Runs.pure ⟨rfl, by simp only [Sail.BitVec.castWidth_eq, storeBytes, write_request], rfl,
      rfl, rfl, rfl, rfl, _, rfl, rfl⟩

/-- The model's MMIO page test (a 40-bit slice of the PA) against the view's `pa >>> 16` test. -/
theorem slice_ne (x : BitVec 56) (K : BitVec 40) (h : x.toNat >>> 16 ≠ K.toNat) :
    (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x 55 16) == K) = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  apply h
  rw [← he]
  have hlt : x.toNat >>> 16 < 2 ^ 40 := by
    rw [Nat.shiftRight_eq_div_pow]; have := x.isLt; omega
  simp only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb]
  rw [BitVec.extractLsb_toNat]
  exact (Nat.mod_eq_of_lt hlt).symm

theorem FrameOk.undefPMRS (l : ChoiceLabel) : FrameOk (undefined_PhysMemRetStatus l ()) := by
  unfold undefined_PhysMemRetStatus; frame_tac

theorem memAccesses_append (l1 l2 : List Event) :
    memAccesses (l1 ++ l2) = memAccesses l1 ++ memAccesses l2 := List.filterMap_append

theorem castWidth_toNat {a b : Nat} (h : a = b) (x : BitVec a) :
    (Sail.BitVec.castWidth (m := b) x).toNat = x.toNat := by
  subst h; rw [Sail.BitVec.castWidth_eq]

theorem byte_eq {n : Nat} (v : BitVec (n * 8)) (j : Nat) :
    (Sail.BitVec.castWidth (m := 8 * 1) (Sail.BitVec.extractLsb v (Int.toNatChecked (8 * (j : Int) +
        7))
        (Int.toNatChecked (8 * (j : Int))))).extractLsb' 0 8 =
      (Sail.BitVec.castWidth (m := 8 * n) v).extractLsb' (8 * j) 8 := by
  have h1 : Int.toNatChecked (8 * (j : Int) + 7) = 8 * j + 7 := by
    rw [Int.toNatChecked_of_nonneg _ (by omega)]; omega
  have h0 : Int.toNatChecked (8 * (j : Int)) = 8 * j := by
    rw [Int.toNatChecked_of_nonneg _ (by omega)]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, castWidth_toNat (by rw [h1, h0]; omega),
    castWidth_toNat (by omega), Sail.BitVec.extractLsb, BitVec.extractLsb_toNat]
  simp only [h1, h0, Nat.shiftRight_zero]
  rw [show 8 * j + 7 - 8 * j + 1 = 8 by omega, Nat.mod_mod]

theorem addInt_one_toNat {w : Nat} (x : BitVec w) (h : x.toNat + 1 < 2 ^ w) :
    (Sail.BitVec.addInt x 1).toNat = x.toNat + 1 := by
  unfold Sail.BitVec.addInt
  rw [BitVec.toNat_add]
  rw [show (BitVec.ofInt w 1).toNat = 1 by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by decide) (by
        exact_mod_cast (show 1 < 2 ^ w by omega))]; rfl]
  exact Nat.mod_eq_of_lt h

theorem ofFn_eq_range_map {α : Type} (n : Nat) (f : Nat → α) :
    List.ofFn (fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

theorem impdef_lse2 (t : State) :
    (__IMPDEF_boolean "FEAT_LSE2: access is atomic" : SailM Bool) t = .ok false t := by
  unfold __IMPDEF_boolean ImpDefBool
  simp
  rfl

theorem storeSingle_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (aligned : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc)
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
  refine Runs.bind ((translateAddress I A.kindT aligned (n : Int)).mono fun ad u h => ?_)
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
    · exact regsAt_data (by rcases A.gpr with h | h <;> rw [h] <;> rfl) _ _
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

theorem castWidth_eq_cast {a b : Nat} (h : a = b) (x : BitVec a) :
    Sail.BitVec.castWidth (m := b) x = x.cast h := by
  subst h; rw [Sail.BitVec.castWidth_eq, BitVec.cast_eq]

/-! ## S3: loads -/

theorem eqRec_eq_cast {a b : Nat} (h : a = b) (x : BitVec a) : (h ▸ x : BitVec b) = x.cast h := by
  subst h; rfl

theorem byte_of_append_lo {k : Nat} (bytes : BitVec (8 * k)) (b : BitVec 8) :
    ((bytes.append b).extractLsb' 0 8) = b := by
  have happ : (bytes.append b).toNat = bytes.toNat <<< 8 ||| b.toNat := BitVec.toNat_append bytes b
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, happ, Nat.shiftRight_zero, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
    Nat.shiftLeft_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

theorem byte_of_append_hi {k : Nat} (bytes : BitVec (8 * k)) (b : BitVec 8) (i : Nat) :
    ((bytes.append b).extractLsb' (8 * (i + 1)) 8) = bytes.extractLsb' (8 * i) 8 := by
  have happ : (bytes.append b).toNat = bytes.toNat <<< 8 ||| b.toNat := BitVec.toNat_append bytes b
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, happ, ← Nat.shiftLeft_add_eq_or_of_lt
      b.isLt,
    Nat.shiftLeft_eq, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (bytes.toNat * 2 ^ 8 + b.toNat) 8, Nat.add_comm, Nat.add_mul_div_right
        _ _ (by decide),
    Nat.div_eq_of_lt b.isLt, Nat.zero_add]

theorem extractLsb'_cast {a b : Nat} (h : a = b) (x : BitVec a) (st : Nat) :
    (x.cast h).extractLsb' st 8 = x.extractLsb' st 8 := by
  subst h; rfl

/-- `readBytes` over present bytes: byte `i` of the value is the memory byte at `addr + i`
  (little-endian). -/
theorem readBytes_run (n : Nat) (addr : Nat) (t : State)
    (h : ∀ i < n, ∃ b, t.mem.get? (addr + i) = some b) :
    ∃ v : BitVec (8 * n), (PreSail.readBytes n addr : SailM _) t = .ok (v, none) t ∧
      ∀ i < n, t.mem.get? (addr + i) = some (v.extractLsb' (8 * i) 8) := by
  induction n generalizing addr with
  | zero => exact ⟨_, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := h 0 (by omega)
    rw [Nat.add_zero] at hb
    rcases k with _ | k
    · refine ⟨b, ?_, ?_⟩
      · unfold PreSail.readBytes
        simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
            hb, pure,
          EStateM.pure]
        done
      · intro i hi
        rw [show i = 0 by omega, Nat.add_zero, hb]
        exact congrArg some (BitVec.eq_of_toNat_eq (by
          rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt b.isLt]))
    · obtain ⟨w, hw, hws⟩ := ih (addr + 1) (fun i hi => by
        obtain ⟨c, hc⟩ := h (i + 1) (by omega); exact ⟨c, by
            rw [Nat.add_assoc, Nat.add_comm 1 i]; exact hc⟩)
      refine ⟨w.append b, ?_, ?_⟩
      · unfold PreSail.readBytes
        simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
            hb, pure,
          EStateM.pure]
        rw [hw]
      · intro i hi
        rcases i with _ | i
        · rw [Nat.add_zero, hb, Nat.mul_zero, byte_of_append_lo]
        · rw [show addr + (i + 1) = addr + 1 + i by omega, hws i (by omega), byte_of_append_hi]

/-- `PhysMemRead` outside the model's MMIO pages, over present bytes: one `memRead` event, memory
unchanged, and
byte `i` of the value is the memory byte at `pa + i`. -/
theorem physMemRead_run (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor) (t : State)
    (hG : ((n ≥b 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (hp : ∀ i < n, ∃ b, t.mem.get? (ad.paddress.address.toNat + i) = some b) :
    Runs (PhysMemRead ad n acc none) t (fun r t' => IsFault__2 r.1 = false ∧
      (∀ i < n, t.mem.get? (ad.paddress.address.toNat + i) = some (r.2.extractLsb' (8 * i) 8)) ∧
      t'.mem = t.mem ∧ t'.regs = t.regs ∧
      t'.choiceState = t.choiceState ∧ t'.cycleCount = t.cycleCount ∧ t'.sailOutput = t.sailOutput ∧
      t'.tags = t.tags ∧
      ∃ e, t'.events = t.events.push e ∧ memAccesses [e] = [(false, ad.paddress.address.toNat, n)])
          := by
  unfold PhysMemRead
  dsimp only
  refine Runs.ite (fun hc => absurd (hG.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  refine Runs.ite (fun hc => absurd (hU.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  obtain ⟨v, hv, hvs⟩ := readBytes_run n ad.paddress.address.toNat
    { t with events := t.events.push (.memRead ad.paddress.address.toNat n (some ad.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) false) } hp
  have hrun : (PreSail.sail_mem_read (read_request acc none n ad.vaddress ad.paddress.address) :
      SailM (Sail.Result ((BitVec (8 * n)) × Option Bool) Fault)) t =
      .ok (Sail.Result.Ok (v, none))
          { t with events := t.events.push (.memRead ad.paddress.address.toNat n
        (some ad.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false) } := by
    unfold PreSail.sail_mem_read
    simp only [bind, EStateM.bind, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, read_request, Option.map_some]
    rw [hv]
    rfl
  exact Runs.bind ⟨_, _, hrun, Runs.pure ⟨rfl, hvs, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩⟩

theorem runs_map {α β : Type} {f : α → β} {x : SailM α} {s : State} {P : β → State → Prop}
    (h : Runs x s (fun a t => P (f a) t)) : Runs (f <$> x) s P := by
  obtain ⟨v, t, h1, h2⟩ := h
  exact ⟨f v, t, by show EStateM.map f x s = _; simp only [EStateM.map, h1], h2⟩

theorem extractLsb'_castWidth {a b : Nat} (h : a = b) (x : BitVec a) (st : Nat) :
    (Sail.BitVec.castWidth (m := b) x).extractLsb' st 8 = x.extractLsb' st 8 := by
  subst h; rw [Sail.BitVec.castWidth_eq]

theorem readSingleData_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (I : InScope s va acc c)
    (hk : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        ∀ i < n, ∃ b, (applyUpdate c.ee s.mem alt.update).get? (pa + i) = some b) :
    Runs (AArch64_MemSingle_read__1 va n acc true false) s
      (fun v s' => ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n v s') := by
  unfold AArch64_MemSingle_read__1
  refine Runs.bind (Runs.assert ?_ ?_)
  · rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt _ _)) fun _ t2 f2 => ?_))
  obtain ⟨Dr, Dm, De, Dc, Dy, Do, Dt⟩ := f1.trans f2
  have I2 : InScope t2 va acc c := inScope_same_regs_mem I Dr Dm
  have hmem2 : memOf t2 = memOf s := by unfold memOf; rw [Dm]
  dsimp only
  have hlse : featureAt t2.regs .FEAT_LSE2 = true := by rw [Dr]; exact Mlse2
  have hmte0 : featureAt t2.regs .FEAT_MTE2 = false := by rw [Dr]; exact Mmte2
  refine Runs.bind (Runs.ofOk (v := true) (by
      unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse]) ?_)
  simp only [↓reduceIte]
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.assert h16 (Runs.pure (Runs.assert hq ?_)))))
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
    (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, hmte0]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  rw [← hmem2] at hall
  refine Runs.bind ((translateAddress I2 (hk.elim Or.inl (fun ha => Or.inr (Or.inr ha))) true (n :
      Int)).mono fun ad u h => ?_)
  obtain ⟨alt, halt, evs, hag, hupd, hacc⟩ := h
  obtain ⟨pa, a, g, p, hok, hmm, hpres⟩ := hall alt halt
  rw [hok] at hag
  obtain ⟨hva, hst, hpa, hps, hattr⟩ := hag
  have hf : IsFault ad = false := by unfold IsFault; rw [hst]; rfl
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have htr : acc.transactional = false := I.plain.1
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [Exception.isFeatureImplemented_run]) ?_)
  simp only [htr, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.false_and]
  have hlb : leafBase acc (translate c (memOf t2) (accessOf acc true) va) t2 = t2 := by
    unfold leafBase; split
    · exact regsAt_data (by rcases hk with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [hlb] at hupd
  obtain ⟨Ur, Um, Ue, Uc, Uy, Uo, Ut⟩ := hupd
  have hmte : featureAt u.regs .FEAT_MTE2 = false := by rw [Ur]; exact hmte0
  have hspe : Register.SPESampleInFlight.get u.regs = false := by rw [Ur, Dr]; exact I.noSPE
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  have h0 := hmm 0 hn1
  rw [Nat.add_zero, ← hpa] at h0
  unfold isMMIO at h0
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0
  have hG' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne _ _ (by
        rw [show (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)).toNat =
      GIC_BASE.toNat by decide]; exact h0.1)
  have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne _ _ (by
        rw [show (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)).toNat =
      UART_BASE.toNat by decide]; exact h0.2)
  refine Runs.ite (fun _ => ?_) (fun _ => ?_) <;>
  · refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
      (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, hmte]) (Runs.pure ?_)))
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.ofOk (v := false) (by
        simp only [PreSail.readReg]; exact congrArg (fun b => EStateM.Result.ok b u) hspe) ?_)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
      Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, pure_bind, ite_self]
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l5 t5 f5 =>
      Runs.frameOk (FrameOk.undefPMRS _) fun _ t6 f6 => ?_))
    try simp only [↓reduceIte]
    obtain ⟨Fr, Fm, Fe, Fc, Fy, Fo, Ft⟩ := ((f3.trans f4).trans f5).trans f6
    have hmem6 : t6.mem = applyUpdate c.ee s.mem alt.update := by rw [Fm, Um, Dm]
    refine Runs.bind (runs_map ((physMemRead_run ad n acc t6 ?_ hU' ?_).mono fun r t7 h7 => ?_))
    · rw [hG', Bool.and_false]
    · intro i hi; rw [hmem6, hpa]; exact hpres i hi
    obtain ⟨hf2, hbytes, hm7, hr7, hc7, hy7, ho7, ht7, -⟩ := h7
    simp only [hf2, Bool.false_eq_true, ↓reduceIte]
    refine Runs.pure ⟨alt, by rw [← hmem2]; exact halt, pa, a, g, p, hok, hr7.trans (Fr.trans
        (Ur.trans Dr)),
      hm7.trans hmem6, fun i hi => ?_, hc7.trans (Fc.trans (Uc.trans Dc)), hy7.trans (Fy.trans
          (Uy.trans Dy)),
      ho7.trans (Fo.trans (Uo.trans Do)), ht7.trans (Ft.trans (Ut.trans Dt))⟩
    rw [← hmem6, ← hpa, hbytes i hi, extractLsb'_castWidth (by omega), extractLsb'_castWidth rfl]

theorem readSingle_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (I : InScope s va acc c) (hk : acc.acctype = AccessType.AccessType_GPR)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        ∀ i < n, ∃ b, (applyUpdate c.ee s.mem alt.update).get? (pa + i) = some b) :
    Runs (AArch64_MemSingle_read__1 va n acc true false) s
      (fun v s' => ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n v s') :=
  readSingleData_run I (Or.inl hk) Mlse2 Mmte2 hn hq hall


theorem isAligned1_of (va : BitVec 64) (n : Nat) (hn : 0 < n) (h : va.toNat % n = 0) :
    IsAligned__1 va (n : Int) = true := by
  have hal : Align_bits va (n : Int) = va := by
    unfold Align_bits Align_int Slice_int get_slice_int fdiv_int
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.toNatInt]
    have hdvd : ((va.toNat : Int) / (n : Int)) * (n : Int) = va.toNat :=
      Int.ediv_mul_cancel (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
    rw [if_neg ?neg1, if_neg ?neg2, hdvd]
    case neg2 => omega
    case neg1 =>
      rintro ⟨hc, -⟩
      have : ¬ ((va.toNat : Int) < 0) := by omega
      simp_all
    have hlt := va.isLt
    have hm : ((va.toNat : Int) % 2 ^ (BitVec.length va + 1)) = va.toNat :=
      Int.emod_eq_of_lt (by omega) (by show (va.toNat : Int) < 2 ^ (64 + 1); omega)
    rw [hm, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
  unfold IsAligned__1; rw [hal]; exact beq_self_eq_true _

theorem FrameOk.undefConstraint (l : ChoiceLabel) : FrameOk (undefined_Constraint l ()) := by
  unfold undefined_Constraint; frame_tac

theorem frame_bump (k : Nat) (t : State) : Frame t (bumpState k t) := ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

theorem frame_skip (ks : List Nat) (t : State) : Frame t (skipState ks t) := by
  induction ks generalizing t with
  | nil => exact Frame.refl t
  | cons k ks ih => exact (frame_bump k t).trans (ih _)

theorem frame_bigEndState (t : State) : Frame t (LdstKit.bigEndState t) :=
  ((frame_bump 739 t).trans (frame_skip _ _)).trans (frame_bump 667 _)

theorem ReadPost.before {s t s' : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (n * 8)}
    (F : Frame s t) (h : ReadPost t r ee n v s') : ReadPost s r ee n v s' := by
  obtain ⟨Fr, Fm, -, Fc, Fy, Fo, Ft⟩ := F
  obtain ⟨alt, halt, pa, a, g, p, hok, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [Fm] at h2 h3
  exact ⟨alt, halt, pa, a, g, p, hok, h1.trans Fr, h2, h3, h4.trans Fc, h5.trans Fy, h6.trans Fo,
      h7.trans Ft⟩

theorem ReadPost.after {s t t' : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (n * 8)}
    (h : ReadPost s r ee n v t) (F : Frame t t') : ReadPost s r ee n v t' := by
  obtain ⟨Fr, Fm, -, Fc, Fy, Fo, Ft⟩ := F
  obtain ⟨alt, halt, pa, a, g, p, hok, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨alt, halt, pa, a, g, p, hok, Fr.trans h1, Fm.trans h2, h3, Fc.trans h4, Fy.trans h5,
      Fo.trans h6,
    Ft.trans h7⟩

theorem ReadPost.cast {s t : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (n * 8)}
    (h : ReadPost s r ee n v t) : ReadPost s r ee n (Sail.BitVec.castWidth (m := n * 8) v) t := by
  rw [Sail.BitVec.castWidth_eq]; exact h

theorem memRead2_alignedSingle_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat} {hi : Bool}
    (I : InScope s va acc c)
    (hk : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD)
    (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n) (hal : isAligned va n =
        true)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        ∀ i < n, ∃ b, (applyUpdate c.ee s.mem alt.update).get? (pa + i) = some b) :
    Runs (Mem_read__2 va n acc false hi) s
      (fun v s' => ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n v s') := by
  have hnv : (acc.acctype == .AccessType_NV2) = false := by
    rcases hk with h | h <;> rw [h] <;> rfl
  have p : LdstKit.BigEnd.bigEndPre s.regs := ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
  have hbe : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at hle
    rw [LdstKit.BigEnd.bigEndian_run' _ hnv s p] at hle
    exact Option.some.inj hle
  have hA : IsAligned__1 va (n : Int) = true :=
    isAligned1_of va n (by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by unfold isAligned at hal; simpa using hal)
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_true, noHalves, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.map _ (FrameOk.undefBvAt _ _)) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, Dm, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  have I4 : InScope t4 va acc c := inScope_same_regs_mem I Dr Dm
  have hmem4 : memOf t4 = memOf s := by unfold memOf; rw [Dm]
  have hlse4 : featureAt t4.regs .FEAT_LSE2 = true := by rw [Dr]; exact M.lse2
  have hmte4 : featureAt t4.regs .FEAT_MTE2 = false := by rw [Dr]; exact M.noMTE2
  have hall4 : ∀ alt ∈ (translate c (memOf t4) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        ∀ i < n, ∃ b, (applyUpdate c.ee t4.mem alt.update).get? (pa + i) = some b := by
    rw [hmem4, Dm]; exact hall
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse4]) ?_)))
  · simp only [↓reduceIte]
    unfold AllInAlignedQuantity
    refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
    rw [show (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) =
        true from hq]
    simp only [↓reduceIte]
    refine runs_map ((readSingleData_run I4 hk hlse4 hmte4 hn hq hall4).mono fun v t5 h5 => ?_)
    rw [hmem4] at h5
    have h5s := ReadPost.before F4 h5
    obtain ⟨-, -, -, -, -, -, -, hr5, -⟩ := id h5s
    have hbe5 : LdstKit.BigEnd.bigEnd0 t5.regs = false := by rw [hr5]; exact hbe
    refine Runs.bind ⟨_, _, LdstKit.BigEnd.bigEndian_run' _ hnv t5 (hr5 ▸ p), ?_⟩
    simp only [hbe5, Bool.false_eq_true, ↓reduceIte]
    exact Runs.pure (ReadPost.cast (ReadPost.cast (ReadPost.after h5s (frame_bigEndState t5))))

theorem memRead_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (I : InScope s va acc c) (hk : acc.acctype = AccessType.AccessType_GPR) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n) (hal : isAligned va n =
        true)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        ∀ i < n, ∃ b, (applyUpdate c.ee s.mem alt.update).get? (pa + i) = some b) :
    Runs (Mem_read va n acc) s
      (fun v s' => ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n v s') := by
  unfold Mem_read
  refine Runs.bind (Runs.assert (by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl) ?_)
  exact runs_map ((memRead2_alignedSingle_run I (Or.inl hk) M hn hq hal (by rw [hk]; rfl) hle
      hall).mono
    fun _ _ h => ReadPost.cast h)


/-! ### Per-byte translation of an aligned access (FetchWord's lane lemma, for `n ∈ {1,2,4,8,16}`)
  -/

theorem block_div (x i K P : Nat) (hK : 0 < K) (hKP : K ∣ P) (hx : x % K = 0) (hi : i < K) :
    (x + i) / P = x / P := by
  obtain ⟨Q, rfl⟩ := hKP
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hx
  rw [Nat.add_comm, Nat.add_mul_div_left i q hK, Nat.div_eq_of_lt hi, Nat.zero_add,
      Nat.mul_div_cancel_left q hK]

theorem sizes_dvd {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (bits : Nat) (hb : 4 ≤
    bits) :
    n ∣ 2 ^ bits := by
  have h16 : 16 ∣ 2 ^ bits := by
    have := Nat.pow_dvd_pow 2 hb; simpa using this
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact Nat.one_dvd _
  · exact Nat.dvd_trans (by decide) h16
  · exact Nat.dvd_trans (by decide) h16
  · exact Nat.dvd_trans (by decide) h16
  · exact h16

theorem lane_toNat {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (va : BitVec 64)
    (aligned : va.toNat % n = 0) (i : Nat) (hi : i < n) :
    (va + BitVec.ofNat 64 i).toNat = va.toNat + i := by
  have total := va.isLt
  have inside : va.toNat + i < 2 ^ 64 := by
    have hd := sizes_dvd hn 64 (by decide)
    have hlt : va.toNat / n < 2 ^ 64 / n := by
      have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
      exact Nat.div_lt_div_of_lt_of_dvd hd total
    have e1 := Nat.div_add_mod va.toNat n
    have e2 := Nat.div_mul_cancel hd
    rw [aligned, Nat.add_zero] at e1
    have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
    have : n * (va.toNat / n) + n ≤ n * (2 ^ 64 / n) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_comm n (2 ^ 64 / n), e2] at this
    omega
  have off : i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt off, Nat.mod_eq_of_lt inside]

theorem lane_cfg {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (s : State) (va : BitVec
    64)
    (aligned : va.toNat % n = 0) (i : Nat) (hi : i < n) : cfgAt s (va + BitVec.ofNat 64 i) = cfgAt s
        va := by
  apply UserView.cfgAt_sameVARange
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, lane_toNat hn va aligned i hi]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [block_div _ _ n _ hn0 (sizes_dvd hn 55 (by decide)) aligned hi]

theorem pageAlt'_singleton (bits : Nat) (alts : List Alt) (pa : Nat) (attrs : Attrs)
    (nG gp : Bool) (u : Option LeafUpdate)
    (same : alts.map (pageAlt' bits) = [{ outcome := .ok (pa >>> bits) attrs nG gp, update := u }])
        :
    ∃ p, alts = [{ outcome := .ok p attrs nG gp, update := u }] ∧ p >>> bits = pa >>> bits := by
  rcases alts with _ | ⟨⟨o, old⟩, rest⟩
  · cases same
  rcases rest with _ | ⟨a, rest⟩
  · cases o <;> simp [pageAlt'] at same
    obtain ⟨⟨page, rfl, rfl, rfl⟩, rfl⟩ := same
    exact ⟨_, rfl, page⟩
  · simp [List.map] at same

/-- The bytes of a naturally aligned `n`-byte access are translated with `va`'s configuration, to
consecutive
physical addresses, with the same leaf update. -/
theorem translateLane {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (s : State) (va :
    BitVec 64)
    (c : Cfg) (ac : Access) (config : cfgAt s va = some c) (aligned : va.toNat % n = 0) (pa : Nat)
    (u : Option LeafUpdate) (ok : okResult (translate c (memOf s) ac va) = some (pa, u)) (i : Nat)
        (hi : i < n) :
    cfgAt s (va + BitVec.ofNat 64 i) = some c ∧
      okResult (translate c (memOf s) ac (va + BitVec.ofNat 64 i)) = some (pa + i, u) := by
  let lane := va + BitVec.ofNat 64 i
  let bits := granuleBits c.tgx
  have laneNat : lane.toNat = va.toNat + i := lane_toNat hn va aligned i hi
  have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  have wide : 4 ≤ bits := Nat.le_trans (by decide : 4 ≤ 12) (granuleBits_ge c.tgx)
  have samePage : va.toNat >>> bits = lane.toNat >>> bits := by
    rw [laneNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      block_div _ _ n _ hn0 (sizes_dvd hn bits wide) aligned hi]
  have ⟨attrs, nG, gp, alternatives⟩ := UserView.okResult_singleton _ pa u ok
  have uniform := (pageUniform c (memOf s) ac va lane (cfgAt_wf config) samePage).2.2.2
  change (translate c (memOf s) ac lane).alts.map (pageAlt' bits) =
    (translate c (memOf s) ac va).alts.map (pageAlt' bits) at uniform
  rw [alternatives] at uniform
  obtain ⟨p, alts, page⟩ := pageAlt'_singleton bits _ pa attrs nG gp u uniform
  have off := offsetKept c (memOf s) ac va ⟨.ok pa attrs nG gp, u⟩ pa attrs nG gp
    (by rw [alternatives]; exact List.mem_singleton_self _) rfl
  have laneOff := offsetKept c (memOf s) ac lane ⟨.ok p attrs nG gp, u⟩ p attrs nG gp
    (by rw [alts]; exact List.mem_singleton_self _) rfl
  have phys : p = pa + i := by
    change pa % (2 ^ bits) = va.toNat % (2 ^ bits) at off
    change p % (2 ^ bits) = lane.toNat % (2 ^ bits) at laneOff
    simp only [Nat.shiftRight_eq_div_pow] at page samePage
    have e0 := Nat.div_add_mod va.toNat (2 ^ bits)
    have e1 := Nat.div_add_mod lane.toNat (2 ^ bits)
    have e2 := Nat.div_add_mod pa (2 ^ bits)
    have e3 := Nat.div_add_mod p (2 ^ bits)
    rw [← samePage] at e1
    rw [page] at e3
    rw [← off] at e0
    rw [← laneOff, laneNat] at e1
    omega
  refine ⟨(lane_cfg hn s va aligned i hi).trans config, ?_⟩
  change okResult (translate c (memOf s) ac lane) = _
  simp only [okResult, alts, phys]

theorem mapM_some_getD {α β : Type} (f : α → Option β) (l : List α) (bs : List β) (d : β)
    (h : l.mapM f = some bs) : ∀ i (hi : i < l.length), f l[i] = some (bs.getD i d) := by
  induction l generalizing bs with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs', rfl⟩ := h
    intro i hi
    rcases i with _ | i
    · simpa using hb
    · simpa using ih bs' hbs' i (by simpa using hi)

theorem readByte_closed (s : State) (va : BitVec 64) (c : Cfg) (pa : Nat) (u : Option LeafUpdate)
    (config : cfgAt s va = some c)
    (translated : okResult (translate c (memOf s)
        { fetch := false, read := true, write := false, aligned := true }
      va) = some (pa, u)) {b : BitVec 8} (seen : el0ReadByte? s va = some b) :
    isMMIO pa = false ∧ (applyUpdate c.ee s.mem u).get? pa = some b := by
  cases device : isMMIO pa
  · exact ⟨rfl, by simpa [el0ReadByte?, config, translated, need, device] using seen⟩
  · simp [el0ReadByte?, config, translated, need, device] at seen

theorem memRead_eq (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_read va n acc = Mem_read__1 va n acc false := by
  have ha : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold Mem_read Mem_read__1
  simp only [ha, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind]

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate

/-- S1 holds. -/
theorem storeSingle_holds : StoreSingle := by
  intro s va acc aligned n v c I A M hn hq hall
  obtain ⟨u, s', h1, h2⟩ := storeSingle_run aligned v I A M.lse2 M.noMTE2 hn hq hall
  refine ⟨u, s', h1, ?_⟩
  rw [← castWidth_eq_cast]
  exact h2

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

/-- S3 holds. -/
theorem loadGPR_holds : LoadGPR := by
  intro s va acc n c bytes I hk hr hw _hflags M hal hn hq hbytes hle
  have hacc : accessOf acc true = { fetch := false, read := true, write := false, aligned := true }
      := by
    unfold accessOf; rw [hk, hr, hw]; rfl
  have hal' : va.toNat % n = 0 := by unfold isAligned at hal; simpa using hal
  have hn1 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  have hby : ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (bytes.getD i 0#8) := by
    intro i hi
    have := mapM_some_getD _ (List.range n) bytes 0#8 hbytes i (by simpa using hi)
    simpa using this
  -- the translation of `va` is a single success
  have hb0 := hby 0 hn1
  rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at hb0
  cases chosen : okResult (translate c (memOf s)
      { fetch := false, read := true, write := false, aligned := true } va) with
  | none => simp [el0ReadByte?, I.cfg, chosen] at hb0
  | some res =>
    obtain ⟨pa0, u0⟩ := res
    have ⟨attrs, nG, gp, alternatives⟩ := UserView.okResult_singleton _ pa0 u0 chosen
    have lane : ∀ i < n, isMMIO (pa0 + i) = false ∧
        (applyUpdate c.ee s.mem u0).get? (pa0 + i) = some (bytes.getD i 0#8) := by
      intro i hi
      obtain ⟨cfgi, oki⟩ := translateLane hn s va c _ I.cfg hal' pa0 u0 chosen i hi
      exact readByte_closed s _ c (pa0 + i) u0 cfgi oki (hby i hi)
    have hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
          ∀ i < n, ∃ b, (applyUpdate c.ee s.mem alt.update).get? (pa + i) = some b := by
      intro alt halt
      rw [hacc, alternatives, List.mem_singleton] at halt
      subst halt
      exact ⟨pa0, attrs, nG, gp, rfl, fun i hi => (lane i hi).1, fun i hi => ⟨_, (lane i hi).2⟩⟩
    obtain ⟨v, s', hrun, post⟩ := memRead_run I hk M hn hq hal hle hall
    obtain ⟨alt, halt, pa, a, g, p, hok, hregs, hmem, hbv, hc, hy, ho, -⟩ := post
    rw [hacc, alternatives, List.mem_singleton] at halt
    subst halt
    cases hok
    refine ⟨v, s', hrun, ?_, ?_, ?_, hc, hy, ho⟩
    · intro l
      have h := CallFootprintFrames.memReadP_outside va n acc false s
      rw [← memRead_eq va n acc hn, hrun] at h
      exact congrFun h l
    · intro i hi
      have h1 := hbv i hi
      rw [(lane i hi).2] at h1
      exact (Option.some.inj h1).symm
    · intro pa u hat
      unfold el0ReadAt? at hat
      simp only [I.cfg, Option.bind_eq_bind, Option.bind_some] at hat
      change okResult (translate c (memOf s)
          { fetch := false, read := true, write := false, aligned := true } va) =
        some (pa, u) at hat
      rw [chosen, Option.some.injEq, Prod.mk.injEq] at hat
      rw [hmem, ← hat.2]

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

/-- S5 holds: it is P1 (`ReadSetLocal`, `readSetLocal`). -/
theorem translateMemCongr_holds : TranslateMemCongr :=
  fun c m m' acc va h => readSetLocal c acc va m m' h

end IsaWitness.Std.Mem.Store

/-! ## S2: the leaf update and the per-byte plan -/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate

theorem upd_fold_out (ee : Bool) (u : LeafUpdate) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8))
    (k : Nat)
    (h : ∀ i ∈ l, u.addr + i ≠ k) :
    (l.foldl (fun m i => m.insert (u.addr + i) (ub ee u i)) m)[k]? = m[k]? := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)), Std.ExtHashMap.getElem?_insert]
    simp [h i List.mem_cons_self]

theorem upd_fold_in (ee : Bool) (u : LeafUpdate) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8))
    (j : Nat)
    (hj : j ∈ l) : (l.foldl (fun m i => m.insert (u.addr + i) (ub ee u i)) m)[u.addr + j]? = some
        (ub ee u j) := by
  induction l generalizing m with
  | nil => cases hj
  | cons i l ih =>
    simp only [List.foldl_cons]
    by_cases hl : j ∈ l
    · exact ih _ hl
    · have hij : j = i := by
        rcases List.mem_cons.mp hj with h | h
        · exact h
        · exact absurd h hl
      subst hij
      rw [upd_fold_out ee u l _ _ (fun i' hi' he => hl (by
        have : i' = j := by omega
        exact this ▸ hi')), Std.ExtHashMap.getElem?_insert_self]

theorem applyUpdate_eq_fold (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (u : LeafUpdate) :
    applyUpdate ee m (some u) = (List.range 8).foldl (fun m i => m.insert (u.addr + i) (ub ee u i))
        m := rfl

theorem applyUpdate_idem (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (u : Option LeafUpdate) :
    applyUpdate ee (applyUpdate ee m u) u = applyUpdate ee m u := by
  cases u with
  | none => rfl
  | some u =>
    apply Std.ExtHashMap.ext_getElem?
    intro k
    by_cases hk : ∃ j < 8, u.addr + j = k
    · obtain ⟨j, hj, rfl⟩ := hk
      rw [applyUpdate_eq_fold, applyUpdate_eq_fold, upd_fold_in _ _ _ _ _ (List.mem_range.mpr hj),
        upd_fold_in _ _ _ _ _ (List.mem_range.mpr hj)]
    · have hout : ∀ i ∈ List.range 8, u.addr + i ≠ k := fun i hi he =>
        hk ⟨i, List.mem_range.mp hi, he⟩
      rw [applyUpdate_eq_fold, upd_fold_out _ _ _ _ _ hout]

theorem applyUpdate_insert_comm (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (u : Option
    LeafUpdate)
    (k : Nat) (b : BitVec 8) (hk : UserView.OutsideLeafWrite u k) :
    applyUpdate ee (m.insert k b) u = (applyUpdate ee m u).insert k b := by
  cases u with
  | none => rfl
  | some u =>
    apply Std.ExtHashMap.ext_getElem?
    intro a
    by_cases ha : ∃ j < 8, u.addr + j = a
    · obtain ⟨j, hj, rfl⟩ := ha
      have hne : k ≠ u.addr + j := fun he => hk u rfl j hj he.symm
      rw [applyUpdate_eq_fold, applyUpdate_eq_fold, upd_fold_in _ _ _ _ _ (List.mem_range.mpr hj),
        Std.ExtHashMap.getElem?_insert, if_neg (by simpa using hne),
        upd_fold_in _ _ _ _ _ (List.mem_range.mpr hj)]
    · have hout : ∀ i ∈ List.range 8, u.addr + i ≠ a := fun i hi he =>
        ha ⟨i, List.mem_range.mp hi, he⟩
      rw [applyUpdate_eq_fold, upd_fold_out _ _ _ _ _ hout, Std.ExtHashMap.getElem?_insert,
        Std.ExtHashMap.getElem?_insert, applyUpdate_eq_fold, upd_fold_out _ _ _ _ _ hout]

theorem applyUpdate_inserts_comm (ee : Bool) (X : Std.ExtHashMap Nat (BitVec 8)) (u : Option
    LeafUpdate)
    (pa : Nat) (f : Nat → BitVec 8) (k : Nat) (hk : ∀ i < k, UserView.OutsideLeafWrite u (pa + i)) :
    applyUpdate ee ((List.range k).foldl (fun m i => m.insert (pa + i) (f i)) X) u =
      (List.range k).foldl (fun m i => m.insert (pa + i) (f i)) (applyUpdate ee X u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons,
      List.foldl_nil, applyUpdate_insert_comm _ _ _ _ _ (hk k (by omega)), ih (fun i hi =>
          hk i (by omega))]

/-- The plan fold of S2 over one translation: `n` bytes at `pa + i`, each with the same leaf update,
is the leaf
update followed by the little-endian store. -/
theorem planFold (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (u : Option LeafUpdate)
    (n : Nat)
    (hn : 1 ≤ n) (v : BitVec (8 * n)) (hout : ∀ i < n, UserView.OutsideLeafWrite u (pa + i)) :
    ((List.range n).map (fun i => (pa + i, u))).zipIdx.foldl (fun m (p : (Nat × Option LeafUpdate) ×
        Nat) =>
        (applyUpdate ee m p.1.2).insert p.1.1 (v.extractLsb' (8 * p.2) 8)) m =
      storeBytes (applyUpdate ee m u) pa v := by
  have hz : ((List.range n).map (fun i => (pa + i, u))).zipIdx = (List.range n).map (fun i =>
      ((pa + i, u), i)) := by
    apply List.ext_getElem <;> simp
  rw [hz, List.foldl_map, storeBytes, ofFn_eq_range_map n (fun j =>
      (pa + j, v.extractLsb' (8 * j) 8)),
    List.foldl_map]
  have key : ∀ k, k + 1 ≤ n →
      (List.range (k + 1)).foldl (fun m i =>
          (applyUpdate ee m u).insert (pa + i) (v.extractLsb' (8 * i) 8)) m =
        (List.range (k + 1)).foldl (fun m i => m.insert (pa + i) (v.extractLsb' (8 * i) 8))
            (applyUpdate ee m u) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_cons,
        List.foldl_nil, ih (by omega), applyUpdate_inserts_comm _ _ _ _ _ _ (fun i hi =>
            hout i (by omega)),
        applyUpdate_idem]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact key k (Nat.le_refl _)

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

theorem mapM_length {α β : Type} (f : α → Option β) (l : List α) (bs : List β) (h : l.mapM f = some
    bs) :
    bs.length = l.length := by
  induction l generalizing bs with
  | nil => simp at h; subst h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs', hbs', rfl⟩ := h
    simp [ih bs' hbs']

theorem StorePost.before {s t s' : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (8 * n)}
    (F : Frame s t) (h : StorePost t r ee n v s') : StorePost s r ee n v s' := by
  obtain ⟨Fr, Fm, Fe, Fc, Fy, Fo, Ft⟩ := F
  obtain ⟨alt, halt, pa, a, g, p, hok, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [Fm] at h2
  rw [Fe] at h3 h4
  exact ⟨alt, halt, pa, a, g, p, hok, h1.trans Fr, h2, h3, h4, h5.trans Fc, h6.trans Fy, h7.trans
      Fo, h8.trans Ft⟩

theorem memSet2_aligned_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n :
    Nat}
    (hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true) (hq : inQuantity16
        va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    Runs (Mem_set__2 va n acc false hi v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n (BitVec.cast
                     (by omega) v) s') := by
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have hA : IsAligned__1 va (n : Int) = true :=
    isAligned1_of va n (by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by unfold isAligned at hal; simpa using hal)
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_true, hasimd, Bool.false_and, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  rw [A.be]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4 (by rw [Dr]; exact I.execEL0) (by
      rw [Dr]; exact I.aarch64)
    (by rw [Dr]; exact I.noA32) (by rw [Dr]; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4.regs = false := by rw [Dr]; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4.trans (frame_bigEndState t4)
  obtain ⟨Er, Em, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have I5 := inScope_same_regs_mem I Er Em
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
    refine (storeSingle_run true _ I5 A hlse5 hmte5 hn hq hall5).mono fun _ s' h => ?_
    rw [hmem5, Sail.BitVec.castWidth_eq, castWidth_eq_cast (by omega)] at h
    exact StorePost.before F5 h

end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

/-- S2a holds. -/
theorem storeGPRAligned_holds : StoreGPRAligned := by
  intro s va acc n hi v c plan I A M hn hal hq hplan hmmio hwrapP hdesc hle hv
  have hacc : accessOf acc true = { fetch := false, read := false, write := true, aligned := true }
      := by
    unfold accessOf; rw [A.read, A.write]; rcases A.gpr with h | h <;> rw [h] <;> rfl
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
  obtain ⟨u, s', hrun, post⟩ := memSet2_aligned_run hi v I A M hn hal hq hle hall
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
  refine ⟨s', hrun, ?_, by rw [hregs], fun x => cfgAt_regs_only s s' x hregs, ?_, hc, hy, ho⟩
  · intro l
    have h := CallFootprintFrames.memSet2_outside va n acc false hi v s
    rw [hrun] at h
    exact congrFun h l
  · rw [hmem, hplanEq]
    exact (planFold c.ee s.mem pa0 u0 n hn1 _ hout).symm

end IsaWitness.Std.Mem.Store
