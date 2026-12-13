/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof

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

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false

namespace IsaWitness.Std.Mem.Store

theorem DataReadFrame.refl (s : State) : DataReadFrame s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem DataReadFrame.trans {s t u : State} (left : DataReadFrame s t) (right : DataReadFrame t u) :
    DataReadFrame s u :=
  ⟨right.regs.trans left.regs, right.mem.trans left.mem, right.choice.trans left.choice,
    right.cycles.trans left.cycles, right.output.trans left.output, right.tags.trans left.tags⟩

theorem DataReadFrame.ofFrame {s t : State} (frame : Frame s t) : DataReadFrame s t :=
  ⟨frame.1, frame.2.1, frame.2.2.2.1, frame.2.2.2.2.1, frame.2.2.2.2.2.1, frame.2.2.2.2.2.2⟩

/-- The ordinary-memory physical transfer, including its hardware success status. -/
theorem rawPhysicalRead_run {s : State} {ad : AddressDescriptor} {acc : AccessDescriptor}
    {n : Nat} (regular : isMMIO ad.paddress.address.toNat = false)
    (present : ∀ i < n, ∃ b, s.mem.get? (ad.paddress.address.toNat + i) = some b) :
    Runs (PhysMemRead ad n acc none) s (fun r t => IsFault__2 r.1 = false ∧
      DataReadFrame s t ∧ ∀ i < n,
        s.mem.get? (ad.paddress.address.toNat + i) = some (r.2.extractLsb' (8 * i) 8)) := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp regular
  have hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  exact (physMemRead_run ad n acc s (by rw [hG, Bool.and_false]) hU present).mono
    fun _ _ ⟨ok, bytes, mem, regs, choice, cycles, output, tags, _⟩ =>
      ⟨ok, ⟨regs, mem, choice, cycles, output, tags⟩, bytes⟩

theorem physicalReadWord_run {s : State} {ad : AddressDescriptor} {acc : AccessDescriptor}
    {n : Nat} (regular : isMMIO ad.paddress.address.toNat = false)
    (present : ∀ i < n, ∃ b, s.mem.get? (ad.paddress.address.toNat + i) = some b) :
    Runs (physicalReadWord ad n acc) s (PhysicalReadPost s ad.paddress.address.toNat) := by
  unfold physicalReadWord
  refine Runs.bind ((rawPhysicalRead_run (acc := acc) regular present).mono fun r t ⟨ok, frame,
      bytes⟩ => ?_)
  simp only [ok, Bool.false_eq_true, ↓reduceIte]
  exact Runs.pure ⟨frame, fun i hi => by
    rw [extractLsb'_castWidth (by omega)]
    exact bytes i hi⟩

-- CORE: extracting a byte from a word after putting a byte in one of its lanes.
theorem readByteUpdate {n : Nat} (value : BitVec (n * 8)) (byte : BitVec 8)
    (j i : Nat) (hi : i < n) :
    (Sail.BitVec.updateSubrange' value (8 * j) 8 byte).extractLsb' (8 * i) 8 =
      if i = j then byte else value.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have wide : 8 * i + bit < n * 8 := by omega
  simp only [BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and]
  rw [VectorHalves.getWrite _ _ _ _ wide]
  by_cases same : i = j
  · subst j
    simp only [ite_eq_left (show 8 * i ≤ 8 * i + bit ∧ 8 * i + bit < 8 * i + 8 by omega),
      Nat.add_sub_cancel_left, ↓reduceIte]
  · have outside : ¬ (8 * j ≤ 8 * i + bit ∧ 8 * i + bit < 8 * j + 8) := by omega
    simp only [ite_eq_right outside, ite_eq_right same, BitVec.getLsbD_extractLsb', hbit,
        decide_true, Bool.true_and]


omit hMF in
private def PhysicalReadPrefix (s : State) (pa n i : Nat)
    (a : AddressDescriptor × PhysMemRetStatus × BitVec (n * 8)) (t : State) : Prop :=
  (i < n → a.1.paddress.address.toNat = pa + i) ∧
    DataReadFrame s t ∧
    ∀ j < i, s.mem.get? (pa + j) = some (a.2.2.extractLsb' (8 * j) 8)

private theorem updateByteWidth {n width : Nat} (v : BitVec (n * 8)) (offset : Nat)
    (b : BitVec 8) (widthOk : width = 8) :
    Sail.BitVec.updateSubrange' v offset width (Sail.BitVec.castWidth b) =
      Sail.BitVec.updateSubrange' v offset 8 b := by
  subst width
  rw [Sail.BitVec.castWidth_eq]

-- CORE: a byte updates just its lane, so the already-read prefix is invariant.
private theorem physicalReadByte_step {s t : State} {pa n i : Nat} {acc : AccessDescriptor}
    {a : AddressDescriptor × PhysMemRetStatus × BitVec (n * 8)}
    (bound : i < n) (noWrap : pa + n ≤ 2 ^ 56) (before : PhysicalReadPrefix s pa n i a t)
    (regular : isMMIO (pa + i) = false) (present : ∃ b, s.mem.get? (pa + i) = some b) :
    Runs (physicalReadByte acc (i : Int) a) t (fun k t' =>
      ∃ a', k = .yield a' ∧ PhysicalReadPrefix s pa n (i + 1) a' t') := by
  obtain ⟨address, frame, bytes⟩ := before
  have address := address bound
  have readAt : isMMIO a.1.paddress.address.toNat = false := address ▸ regular
  have atByte : ∀ j < 1, ∃ b, t.mem.get? (a.1.paddress.address.toNat + j) = some b := by
    intro j hj
    rw [show j = 0 by omega, Nat.add_zero, frame.mem, address]
    exact present
  unfold physicalReadByte
  refine Runs.bind ((rawPhysicalRead_run (acc := acc) readAt atByte).mono fun r u ⟨ok, effect,
      entry⟩ => ?_)
  simp only [ok, Bool.false_eq_true, ↓reduceIte]
  refine Runs.pure ⟨_, rfl, ?_, frame.trans effect, ?_⟩
  · intro live
    change (BitVec.addInt a.1.paddress.address 1).toNat = pa + (i + 1)
    rw [addInt_one_toNat _ (by rw [address]; omega), address, Nat.add_assoc]
  · intro j hj
    have castHi : Sail.Int.toNatChecked (8 * (i : Int) + 7) = 8 * i + 7 := by
      rw [Int.toNatChecked_of_nonneg _ (by omega)]
      omega
    have castLo : Sail.Int.toNatChecked (8 * (i : Int)) = 8 * i := by
      rw [Int.toNatChecked_of_nonneg _ (by omega)]
      omega
    simp only [castLo, Sail.BitVec.updateSubrange]
    have width : (Sail.Int.toNatChecked (8 * (i : Int) + 7) -
        Sail.Int.toNatChecked (8 * (i : Int)) + 1) = 8 := by rw [castHi, castLo]; omega
    rw [updateByteWidth _ _ _ width, readByteUpdate _ _ _ _ (by omega)]
    by_cases eq : j = i
    · subst j
      simp only [↓reduceIte]
      have read := entry 0 (by decide)
      simp only [Nat.add_zero, Nat.mul_zero, address, frame.mem] at read
      rwa [show r.2.extractLsb' 0 8 = r.2 from BitVec.extractLsb'_eq_self] at read
    · simp only [ite_eq_right eq]
      exact bytes j (by omega)

/-- The non-atomic physical loop reads the same contiguous data bytes in index order. -/
theorem physicalReadLoop_run {s : State} {ad : AddressDescriptor} {acc : AccessDescriptor}
    {n : Nat} (initialStatus : PhysMemRetStatus) (initialValue : BitVec (n * 8))
    (noWrap : ad.paddress.address.toNat + n ≤ 2 ^ 56)
    (regular : ∀ i < n, isMMIO (ad.paddress.address.toNat + i) = false)
    (present : ∀ i < n, ∃ b, s.mem.get? (ad.paddress.address.toNat + i) = some b) :
    Runs (forIn (m := SailM) (RangeFold.bounds n) (ad, initialStatus, initialValue)
        (physicalReadByte acc))
      s (fun r t => PhysicalReadPost s ad.paddress.address.toNat r.2.2 t) := by
  exact (runs_forIn_bounds n (physicalReadByte acc) (PhysicalReadPrefix s ad.paddress.address.toNat
      n)
    (fun i hi _ _ inv => physicalReadByte_step hi noWrap inv (regular i hi) (present i hi))
    _ s ⟨fun _ => by rw [Nat.add_zero], DataReadFrame.refl s, fun j hj =>
        absurd hj (Nat.not_lt_zero j)⟩ rfl).mono
    fun _ _ ⟨_, frame, bytes⟩ => ⟨frame, bytes⟩


-- CORE: the concatenated word uses the low word for the first lanes and the high word for the rest.
theorem readAppendLow {k : Nat} (hi lo : BitVec (k * 8)) (i : Nat) (valid : i < k) :
    (hi ++ lo).extractLsb' (8 * i) 8 = lo.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have inLow : 8 * i + z < k * 8 := by omega
  simp only [BitVec.getLsbD_extractLsb', hz, decide_true, Bool.true_and, BitVec.getLsbD_append,
    inLow, ↓reduceIte]

theorem readAppendHigh {k : Nat} (hi lo : BitVec (k * 8)) (i : Nat) :
    (hi ++ lo).extractLsb' (8 * (k + i)) 8 = hi.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have high : ¬ (8 * (k + i) + z < k * 8) := by omega
  simp only [BitVec.getLsbD_extractLsb', hz, decide_true, Bool.true_and, BitVec.getLsbD_append,
    ite_eq_right high, show 8 * (k + i) + z - k * 8 = 8 * i + z by omega]

private theorem advancePhysical_address (ad : AddressDescriptor) (offset : Nat)
    (fits : ad.paddress.address.toNat + offset < 2 ^ 56) :
    (advancePhysical ad offset).paddress.address.toNat = ad.paddress.address.toNat + offset := by
  change (BitVec.addInt ad.paddress.address (offset : Int)).toNat = _
  unfold Sail.BitVec.addInt
  rw [BitVec.toNat_add]
  have hOffset : (BitVec.ofInt 56 (offset : Int)).toNat = offset := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (Int.natCast_nonneg offset) (by
        exact_mod_cast (show offset < 2 ^ 56 by omega))]
    rfl
  rw [hOffset, Nat.mod_eq_of_lt fits]

theorem physicalReadHalves_run {s : State} {ad : AddressDescriptor} {acc : AccessDescriptor}
    {half : Nat} (positive : 0 < half)
    (noWrap : ad.paddress.address.toNat + (half + half) ≤ 2 ^ 56)
    (regular : ∀ i < half + half, isMMIO (ad.paddress.address.toNat + i) = false)
    (present : ∀ i < half + half, ∃ b, s.mem.get? (ad.paddress.address.toNat + i) = some b) :
    Runs (physicalReadHalves ad half acc) s (PhysicalReadPost s ad.paddress.address.toNat) := by
  have regLow : isMMIO ad.paddress.address.toNat = false := by
      simpa only [Nat.add_zero] using regular 0 (by omega)
  have regHigh : isMMIO (advancePhysical ad half).paddress.address.toNat = false := by
    rw [advancePhysical_address _ _ (by omega)]
    exact regular half (by omega)
  unfold physicalReadHalves
  refine Runs.bind ((physicalReadWord_run (acc := acc) regLow
    (fun i hi => present i (by omega))).mono fun low t ⟨lowFrame, lowBytes⟩ => ?_)
  refine Runs.bind ((physicalReadWord_run (acc := acc) regHigh (fun i hi => ?_)).mono
    fun high u ⟨highFrame, highBytes⟩ => ?_)
  · rw [lowFrame.mem, advancePhysical_address _ _ (by omega), Nat.add_assoc]
    exact present (half + i) (by omega)
  refine Runs.pure ⟨lowFrame.trans highFrame, fun i hi => ?_⟩
  rw [extractLsb'_castWidth (by omega)]
  by_cases isLow : i < half
  · rw [readAppendLow _ _ _ isLow]
    exact lowBytes i isLow
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show half ≤ i by omega)
    rw [readAppendHigh _ _ _]
    have h := highBytes j (by omega)
    rwa [lowFrame.mem, advancePhysical_address _ _ (by omega), Nat.add_assoc] at h




end IsaWitness.Std.Mem.Store
