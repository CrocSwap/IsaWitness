/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPairWH
import IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH

/-! Successful data writes, retaining exact occurrence counters and erased events. -/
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

def erased (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor) : Event :=
  .memWrite ad.paddress.address.toNat n (some ad.vaddress.toNat)
    (AccessDescriptor_to_Access_kind acc) none none

theorem physical {ad : AddressDescriptor} {n : Nat} (acc : AccessDescriptor)
    (v : BitVec (8 * n)) (s : State) (reg : isMMIO ad.paddress.address.toNat = false) :
    Runs (PhysMemWrite ad n acc none v) s (fun status t =>
      IsFault__2 status = false ∧ t.choiceOcc = s.choiceOcc ∧
      t.choiceState = s.choiceState ∧ t.regs = s.regs ∧
      ∃ e, t.events = s.events.push e ∧ eraseValue e = erased ad n acc) := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp reg
  have hG0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  have hG : ((n == 4) && (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG0, Bool.and_false]
  unfold PhysMemWrite
  dsimp only
  refine Runs.ite (fun hc => absurd (hG.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  refine Runs.ite (fun hc => absurd (hU.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  refine Runs.bind ⟨_, _, sailMemWrite_run _ _ rfl s, ?_⟩
  exact Runs.pure ⟨rfl, rfl, rfl, rfl, _, rfl, rfl⟩

def atomic (ad : AddressDescriptor) : Bool :=
  ((ad.memattrs.memtype == .MemType_Normal) && (ad.memattrs.inner.attrs == MemAttr_WB)) &&
    (ad.memattrs.outer.attrs == MemAttr_WB)

def second (ad : AddressDescriptor) (n : Nat) : AddressDescriptor :=
  { ad with paddress := { ad.paddress with address := Sail.BitVec.addInt ad.paddress.address (n / 2 : Nat) } }

def events (ad : AddressDescriptor) (acc : AccessDescriptor) (n : Nat) (pair : Bool) : List Event :=
  if atomic ad || !pair then [erased ad n acc]
  else [erased ad (n/2) acc, erased (second ad n) (n/2) acc]

def after (ad : AddressDescriptor) (pair : Bool) (m : State) : State :=
  if atomic ad || !pair then skipState [1636, 1637] m
  else skipState [1636, 1637, 1638, 1639] m

private theorem drawPMRS {l : ChoiceLabel} {s : State} {P : PhysMemRetStatus → State → Prop}
    (k : ∀ v, P v s) : Runs (undefined_PhysMemRetStatus l ()) s P := by
  obtain ⟨v, e, _⟩ := undefPMRS_pair (s₁ := s) (s₂ := s) l rfl
  exact ⟨_, _, e, k v⟩

private theorem drawBool {l : ChoiceLabel} {s : State} {P : Bool → State → Prop}
    (k : ∀ v, P v s) : Runs (undefined_bool_at l ()) s P := by
  obtain ⟨v, e, _⟩ := undefBool_pair (s₁ := s) (s₂ := s) l rfl
  exact ⟨_, _, e, k v⟩

private theorem drawBV {l : ChoiceLabel} {n : Nat} {s : State} {P : BitVec n → State → Prop}
    (k : ∀ v, P v s) : Runs (undefined_bitvector_at l n) s P := by
  obtain ⟨v, e, _⟩ := undefBvAt_pair (s₁ := s) (s₂ := s) l n rfl
  exact ⟨_, _, e, k v⟩

private theorem occ {site : Nat} {s : State} {P : ChoiceLabel → State → Prop}
    (k : ∀ l, P l (bumpState site s)) : Runs (occLabel site) s P :=
  ⟨nextLabel site s, _, rfl, k _⟩

theorem single {s m : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {ad : AddressDescriptor} (pair : Bool) (v : BitVec (n * 8))
    (I : InScope s va acc c) (A : StoreAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (sz : pair = true → n = 8 ∨ n = 16) (qty : inQuantity16 va n)
    (tr : AArch64_TranslateAddress va acc true (n : Int) s = .ok ad m)
    (nf : IsFault ad = false) (reg : m.regs = s.regs)
    (ram : ∀ i < n, isMMIO (ad.paddress.address.toNat + i) = false)
    (bound : ad.paddress.address.toNat + n ≤ 2 ^ 56) :
    Runs (AArch64_MemSingle_set__1 va n acc true pair v) s (fun _ t =>
      t.choiceOcc = (after ad pair m).choiceOcc ∧
      ∃ es, t.events.toList = m.events.toList ++ es ∧ es.map eraseValue = events ad acc n pair) := by
  have h0 := ram 0 (by omega)
  rw [Nat.add_zero] at h0
  unfold AArch64_MemSingle_set__1
  refine Runs.bind (Runs.assert ?_ ?_)
  · rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.ofOk (v := true) (by
    unfold HaveLSE2Ext; rw [feature_run, M.lse2]) ?_)
  simp only [↓reduceIte]
  have h16 : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.assert h16 (Runs.pure (Runs.assert qty ?_)))))
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false) (by
    unfold HaveMTE2Ext; rw [feature_run, M.noMTE2]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  refine Runs.bind (Runs.pure ?_)
  refine Runs.bind ⟨_, _, tr, ?_⟩
  simp only [nf, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [feature_run]) ?_)
  simp only [I.plain.1, Bool.false_eq_true, ↓reduceIte, pure_bind, ite_self]
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false) (by
    unfold HaveMTE2Ext; rw [feature_run, reg, M.noMTE2]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.ofOk (v := false) (by
    simp only [PreSail.readReg]; exact congrArg (fun b => EStateM.Result.ok b m) (reg ▸ I.noSPE)) ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind (occ fun _ => drawPMRS fun _ => ?_))
  refine Runs.bind (Runs.bind (occ fun _ => drawBool fun _ => ?_))
  simp only [A.plain.1, A.plain.2.1, A.plain.2.2.1, A.plain.2.2.2.1, A.plain.2.2.2.2.1,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.ite (fun h => Runs.pure ?T) (fun h => Runs.pure ?F))
  case T h =>
    have ha : atomic ad = true := h
    simp only [↓reduceIte]
    refine Runs.bind ((physical acc _ _ h0).mono fun _ t ht => ?_)
    obtain ⟨hf, occEq, _, _, e, push, er⟩ := ht
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    refine Runs.pure ⟨?_, [e], ?_, ?_⟩
    · simp only [after, ha, Bool.true_or, ↓reduceIte]; exact occEq
    · rw [push, Array.toList_push]; rfl
    · simp [events, ha, er]
  case F h =>
    have ha : atomic ad = false := Bool.eq_false_iff.mpr h
    cases pair
    · simp only [Bool.not_false, ↓reduceIte]
      refine Runs.bind ((physical acc _ _ h0).mono fun _ t ht => ?_)
      obtain ⟨hf, occEq, _, _, e, push, er⟩ := ht
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      refine Runs.pure ⟨?_, [e], ?_, ?_⟩
      · simp only [after, ha, Bool.not_false, Bool.false_or, ↓reduceIte]; exact occEq
      · rw [push, Array.toList_push]; rfl
      · simp [events, ha, er]
    · have hn := sz rfl
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
      refine Runs.bind (Runs.assert (by rcases hn with rfl | rfl <;> rfl) ?_)
      refine Runs.bind (Runs.bind (occ fun _ => runs_map (drawBV fun _ => ?_)))
      refine Runs.bind (Runs.bind (occ fun _ => runs_map (drawBV fun _ => ?_)))
      refine Runs.bind ((physical acc _ _ h0).mono fun _ t ht => ?_)
      obtain ⟨hf, occEq, _, _, e, push, er⟩ := ht
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have half : Sail.Int.toNatChecked ((n : Int).ediv 2) = n / 2 := by
        rcases hn with rfl | rfl <;> rfl
      refine Runs.bind ((physical acc _ _ ?_).mono fun _ u hu => ?_)
      · dsimp only
        have add (x : BitVec 56) (k : Nat) (h : x.toNat + k < 2 ^ 56) :
            (Sail.BitVec.addInt x (k : Int)).toNat = x.toNat + k := by
          unfold Sail.BitVec.addInt
          rw [BitVec.toNat_add, show (BitVec.ofInt 56 (k : Int)).toNat = k by
            rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]; rfl]
          exact Nat.mod_eq_of_lt h
        rw [add _ _ (by rw [half]; omega), half]
        exact ram _ (by omega)
      obtain ⟨hf', occEq', _, _, e', push', er'⟩ := hu
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      refine Runs.pure ⟨?_, [e,e'], ?_, ?_⟩
      · simp only [after, ha, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact occEq'.trans occEq
      · rw [push', Array.toList_push, push, Array.toList_push, List.append_assoc]; rfl
      · simp only [List.map_cons, List.map_nil, er, er', events, ha, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte, half, second]

theorem after_occ {ad : AddressDescriptor} {pair : Bool} {m₁ m₂ : State}
    (h : m₁.choiceOcc = m₂.choiceOcc) : (after ad pair m₁).choiceOcc = (after ad pair m₂).choiceOcc := by
  unfold after
  split <;> simp only [skipState, List.foldl_cons, List.foldl_nil, bumpState, h]


theorem single_pairWH
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop}
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (hmde₂ : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₂.regs) = 0#1)
    (hhde₂ : _get_EDSCR_Type_HDE (Register._EDSCR.get s₂.regs) = 0#1)
    (htlb₂ : Register.__tlb_enabled.get s₂.regs = false)
    (hrme₂ : featureAt s₂.regs .FEAT_RME = false)
    (hwregs : WalkRegsEqHDE s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)

    (gpr : acc.acctype = AccessType.AccessType_GPR)
    (ok : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (pair : Bool) (v₁ v₂ : BitVec (n * 8))
    (A : StoreAcc acc) (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (sz : pair = true → n = 8 ∨ n = 16) (qty : inQuantity16 va n) :
    ∃ t₁ t₂, AArch64_MemSingle_set__1 va n acc true pair v₁ s₁ = .ok () t₁ ∧
      AArch64_MemSingle_set__1 va n acc true pair v₂ s₂ = .ok () t₂ ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s₁ t₁ s₂ t₂ := by
  obtain ⟨ad, m₁, m₂, es₁, es₂, tr₁, tr₂, nf, ram, bound, e₁, e₂, ev, r₁, r₂, _, _, oc⟩ :=
    MemReadPairWH.storeWalk_pairWH hreg hmde hhde htlb hrme hmde₂ hhde₂ htlb₂ hrme₂
      hwregs hcs hocc hmem htab I₁ I₂ gpr ok
  obtain ⟨_, t₁, run₁, o₁, xs, x, ex⟩ := single pair v₁ I₁ A M₁ size sz qty tr₁ nf r₁ ram bound
  obtain ⟨_, t₂, run₂, o₂, ys, y, ey⟩ := single pair v₂ I₂ A M₂ size sz qty tr₂ nf r₂ ram bound
  refine ⟨t₁, t₂, run₁, run₂, o₁.trans ((after_occ oc).trans o₂.symm), ?_⟩
  rw [e₁, List.append_assoc] at x
  rw [e₂, List.append_assoc] at y
  refine ⟨_,_,x,y,?_⟩
  rw [List.map_append, List.map_append, ev, ex, ey]

def start (s : State) := LdstKit.bigEndState (bumpState 1647 (bumpState 1646 s))

theorem start_frame (s : State) : Frame s (start s) := by
  have f : Frame s (bumpState 1647 (bumpState 1646 s)) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact f.trans (frame_bigEndState _)

private theorem drawConstraint {l : ChoiceLabel} {s : State} {P : Constraint → State → Prop}
    (k : ∀ v, P v s) : Runs (undefined_Constraint l ()) s P := by
  obtain ⟨v, e, _⟩ := undefConstraint_pair (s₁ := s) (s₂ := s) l rfl
  exact ⟨_, _, e, k v⟩

theorem qty_run {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (pair : Bool) (v : BitVec (n * 8))
    (I : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : isAligned va (if pair then n / 2 else n) = true)
    (sz : pair = true → n = 8 ∨ n = 16)
    (le : runVal (BigEndian acc.acctype) s = some false)
    (qty : inQuantity16 va n)
    (h : AArch64_MemSingle_set__1 va n acc true pair (Sail.BitVec.castWidth v) (start s) = .ok () t) :
    Mem_set__2 va n acc pair false v s = .ok () t := by
  suffices Runs (Mem_set__2 va n acc pair false v) s (fun _ u => u = t) by
    obtain ⟨_, _, run, rfl⟩ := this
    exact run
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [gpr] at le
    unfold runVal at le
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at le
    exact Option.some.inj le
  have al : IsAligned__1 va (if pair then (Int.toNatChecked ((n : Int).ediv 2) : Nat) else (n : Int)) = true := by
    have he : Int.toNatChecked ((n : Int).ediv 2) = n / 2 := by
      rcases size with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [he, show (if pair then ((n / 2 : Nat) : Int) else (n : Int)) = ((if pair then n / 2 else n : Nat) : Int) by cases pair <;> rfl]
    exact isAligned1_of va (if pair then n / 2 else n) (by
      cases pair
      · rcases size with rfl|rfl|rfl|rfl|rfl <;> decide
      · rcases sz rfl with rfl|rfl <;> decide)
      (by unfold isAligned at aligned; simpa using aligned)
  have noasimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  unfold Mem_set__2
  dsimp only
  simp only [al, Bool.not_true, Bool.false_eq_true, noasimd, pure_bind, ↓reduceIte]
  refine Runs.bind (Runs.bind (occ fun _ => drawConstraint fun _ => ?_))
  refine Runs.bind (Runs.bind (occ fun _ => drawBool fun _ => ?_))
  rw [gpr]
  let b := bumpState 1647 (bumpState 1646 s)
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run b I.execEL0 I.aarch64 I.noA32 I.aa64el0, ?_⟩
  have hb : LdstKit.bigEnd b.regs = false := hbe
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have lse : featureAt (start s).regs .FEAT_LSE2 = true := by rw [(start_frame s).1]; exact M.lse2
  have h16 : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.ofOk (v := true) (by
    unfold HaveLSE2Ext; rw [feature_run]; exact congrArg (fun x => EStateM.Result.ok x (start s)) lse)
    ?_))
  simp only [↓reduceIte]
  unfold AllInAlignedQuantity
  refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
  unfold inQuantity16 at qty
  simp only [qty, ↓reduceIte]
  refine Runs.bind (Runs.assert (by rcases size with rfl|rfl|rfl|rfl|rfl <;> rfl) ?_)
  exact ⟨_, _, h, rfl⟩

theorem qty_pairWH
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop}
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (hmde₂ : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₂.regs) = 0#1)
    (hhde₂ : _get_EDSCR_Type_HDE (Register._EDSCR.get s₂.regs) = 0#1)
    (htlb₂ : Register.__tlb_enabled.get s₂.regs = false)
    (hrme₂ : featureAt s₂.regs .FEAT_RME = false)
    (hwregs : WalkRegsEqHDE s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)

    (gpr : acc.acctype = AccessType.AccessType_GPR)
    (ok : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (pair : Bool) (v₁ v₂ : BitVec (n * 8))
    (A : StoreAcc acc) (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (sz : pair = true → n = 8 ∨ n = 16)
    (aligned : isAligned va (if pair then n / 2 else n) = true)
    (le₁ : runVal (BigEndian acc.acctype) s₁ = some false)
    (le₂ : runVal (BigEndian acc.acctype) s₂ = some false)
    (qty : inQuantity16 va n) :
    ∃ t₁ t₂, Mem_set__2 va n acc pair false v₁ s₁ = .ok () t₁ ∧
      Mem_set__2 va n acc pair false v₂ s₂ = .ok () t₂ ∧ t₁.choiceOcc = t₂.choiceOcc ∧
      IsaWitness.Std.TwoRun.SameObs eraseValue s₁ t₁ s₂ t₂ := by
  have f₁ := start_frame s₁
  have f₂ := start_frame s₂
  have J₁ := inScope_same_regs_mem I₁ f₁.1 f₁.2.1
  have J₂ := inScope_same_regs_mem I₂ f₂.1 f₂.2.1
  have M₁' : MemPremises (start s₁) :=
    ⟨f₁.1 ▸ M₁.lse2, f₁.1 ▸ M₁.noMTE2,
      (runVal_regs (alignmentEnforced_det s₁ I₁.execEL0) f₁.1).trans M₁.noAlignCheck⟩
  have M₂' : MemPremises (start s₂) :=
    ⟨f₂.1 ▸ M₂.lse2, f₂.1 ▸ M₂.noMTE2,
      (runVal_regs (alignmentEnforced_det s₂ I₂.execEL0) f₂.1).trans M₂.noAlignCheck⟩
  have mem : memOf (start s₁) = memOf s₁ := by unfold memOf; rw [f₁.2.1]
  have reg : runVal (TranslationRegime EL0) (start s₁) = some .Regime_EL20 := by
    obtain ⟨_, f⟩ := cfgAt_facts I₁.cfg
    obtain ⟨_, g⟩ := cfgAt_facts J₁.cfg
    exact g.regime.trans (f.regime.symm.trans hreg)
  have oc : (start s₁).choiceOcc = (start s₂).choiceOcc := by
    unfold start
    refine MemReadPPairWH.bigEndState_choiceOcc_eq ?_ ?_
    · exact hwregs
    simp only [bumpState, hocc]
  obtain ⟨t₁,t₂,left,right,counters,obs⟩ := single_pairWH (pubMem := pubMem) reg
    (f₁.1 ▸ hmde) (f₁.1 ▸ hhde) (f₁.1 ▸ htlb) (f₁.1 ▸ hrme)
    (f₂.1 ▸ hmde₂) (f₂.1 ▸ hhde₂) (f₂.1 ▸ htlb₂) (f₂.1 ▸ hrme₂)
    (by rw [f₁.1, f₂.1]; exact hwregs)
    (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) oc
    (by rw [f₁.2.1, f₂.2.1]; exact hmem)
    (by rw [mem]; exact htab) J₁ J₂ gpr (by rw [mem]; exact ok)
    pair (Sail.BitVec.castWidth (m := n * 8) v₁) (Sail.BitVec.castWidth v₂) A M₁' M₂' size sz qty
  refine ⟨_, _, qty_run pair v₁ I₁ gpr M₁ size aligned sz le₁ qty left,
    qty_run pair v₂ I₂ gpr M₂ size aligned sz le₂ qty right, counters, ?_⟩
  unfold IsaWitness.Std.TwoRun.SameObs at obs
  rw [f₁.2.2.1, f₂.2.2.1] at obs
  exact obs


def crossStart (s : State) := bumpState 1651 (bumpState 1650 (start s))

theorem cross_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat} (size : n = 4 ∨ n = 8) (v : BitVec (n * 2 * 8)) (I : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (M : MemPremises s) (aligned : isAligned va n = true)
    (le : runVal (BigEndian acc.acctype) s = some false) (qty : ¬ inQuantity16 va (n * 2))
    {P : Unit → State → Prop}
    (h : ∀ lo hi : BitVec (n * 8), Runs (do
        AArch64_MemSingle_set__1 va n acc true false lo
        AArch64_MemSingle_set__1 (Sail.BitVec.addInt va (n : Int)) n acc true false hi) (crossStart s) P) :
    Runs (Mem_set__2 va (n * 2) acc true false v) s P := by
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [gpr] at le
    unfold runVal at le
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at le
    exact Option.some.inj le
  have al : IsAligned__1 va (Int.toNatChecked (((n * 2 : Nat) : Int).ediv 2)) = true :=
    by
      have e : Int.toNatChecked (((n * 2 : Nat) : Int).ediv 2) = n := by rcases size with rfl|rfl <;> rfl
      rw [e]
      exact isAligned1_of va n (by omega) (by unfold isAligned at aligned; simpa using aligned)
  have noasimd : (acc.acctype == .AccessType_ASIMD && (n * 2 : Nat) == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  have nq : (Align_bits (Sail.BitVec.subInt (Sail.BitVec.addInt va ((n * 2 : Nat) : Int)) 1) 16 ==
      Align_bits va 16) = false := by unfold inQuantity16 at qty; simpa using qty
  rcases size with rfl | rfl
  all_goals
    unfold Mem_set__2
    dsimp only
    simp only [al, Bool.not_true, Bool.false_eq_true, noasimd, pure_bind, ↓reduceIte]
    refine Runs.bind (Runs.bind (occ fun _ => drawConstraint fun _ => ?_))
    refine Runs.bind (Runs.bind (occ fun _ => drawBool fun _ => ?_))
    rw [gpr]
    let b := bumpState 1647 (bumpState 1646 s)
    refine Runs.bind ⟨_, _, LdstKit.bigEndian_run b I.execEL0 I.aarch64 I.noA32 I.aa64el0, ?_⟩
    have hb : LdstKit.bigEnd b.regs = false := hbe
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.pure ?_)
    have lse : featureAt (start s).regs .FEAT_LSE2 = true := by rw [(start_frame s).1]; exact M.lse2
    refine Runs.bind (Runs.bind (Runs.ofOk (v := true) (by
      unfold HaveLSE2Ext; rw [feature_run]; exact congrArg (fun x => EStateM.Result.ok x (start s)) lse)
      ?_))
    simp only [↓reduceIte]
    unfold AllInAlignedQuantity
    refine Runs.bind (Runs.assert rfl (Runs.pure ?_))
    simp only [nq, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    refine Runs.bind (Runs.assert (by decide) ?_)
    refine Runs.bind (Runs.bind (occ fun _ => runs_map (drawBV fun _ => ?_)))
    refine Runs.bind (Runs.bind (occ fun _ => runs_map (drawBV fun _ => ?_)))
    refine Runs.bind (Runs.assert (by decide) ?_)
    refine Runs.bind (Runs.bind (Runs.ofOk (v := featureAt (crossStart s).regs .FEAT_LRCPC3)
      (by unfold HaveLRCPC3Ext; rw [feature_run]; rfl) (Runs.pure ?_)))
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.assert (by decide) ?_)
    exact h _ _

private theorem bytes_some {n : Nat} {s : State} {pa : Nat} {v : BitVec (8*n)}
    {ee : Bool} {u : Option LeafUpdate} (x : Nat) (h : (s.mem.get? x).isSome) :
    ((storeBytes (applyUpdate ee s.mem u) pa v).get? x).isSome := by
  have ins (ps : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8))
      (hx : (m.get? x).isSome) :
      ((ps.foldl (fun a p => a.insert p.1 p.2) m).get? x).isSome := by
    induction ps generalizing m with
    | nil => exact hx
    | cons p ps ih =>
      apply ih
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · exact hx
  exact ins _ _ (applyUpdate_isSome ee s.mem u x h)

theorem carry {s t : State} {c : Cfg} {va next : BitVec 64} {acc : AccessDescriptor}
    {pa pb : Nat} {u w : Option LeafUpdate} {n : Nat} {v : BitVec (8 * n)} {pubMem : Nat → Prop}
    (scope : InScope s next acc c)
    (first : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa,u))
    (last : okResult (translate c (memOf s) (accessOf acc true) next) = some (pb,w))
    (tab : ∀ a ∈ (translate c (memOf s) (accessOf acc true) next).reads, ∀ i < 8, pubMem (a + i))
    (priv : ∀ i < n, ¬ pubMem (pa + i))
    (post : StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n v t) :
    InScope t next acc c ∧
    (∃ w', okResult (translate c (memOf t) (accessOf acc true) next) = some (pb,w')) ∧
    (∀ a ∈ (translate c (memOf t) (accessOf acc true) next).reads, ∀ i < 8, pubMem (a + i)) ∧
    t.regs = s.regs ∧ t.choiceState = s.choiceState ∧
    (∀ a, pubMem a → t.mem.get? a = (applyUpdate c.ee s.mem u).get? a) ∧
    t.events.toList.take s.events.size = s.events.toList := by
  obtain ⟨alt, mem, _, _, _, _, success, reg, mt, _, pref, choice, _⟩ := post
  obtain ⟨_, _, _, singleton⟩ := UserView.okResult_singleton _ pa u first
  rw [singleton, List.mem_singleton] at mem
  subst alt
  cases success
  have clean (a : Nat) (hp : pubMem a) :
      t.mem.get? a = (applyUpdate c.ee s.mem u).get? a := by
    rw [mt, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?, storeBytes_getElem?_out]
    intro i hi e
    exact priv i hi (by rw [e]; exact hp)
  let m : PhysMem := fun a => (applyUpdate c.ee s.mem u).getD a 0
  have update : (translate c m (accessOf acc true) next).reads =
        (translate c (memOf s) (accessOf acc true) next).reads ∧
      (okResult (translate c m (accessOf acc true) next)).map Prod.fst = some pb := by
    unfold m
    cases hu : u with
    | none => exact ⟨rfl, by change (okResult (translate c (memOf s) _ _)).map Prod.fst = _; rw [last]; rfl⟩
    | some U =>
      rw [memOf_applyUpdate]
      have valid : ValidUpdates (memOf s) c [U] := by
        constructor
        · intro x hx
          rw [List.mem_singleton.mp hx]
          exact valid_of_okResult c (memOf s) (accessOf acc true) va (hu ▸ first)
        · simp
      have h := translate_after_updates c (memOf s) [U] valid (accessOf acc true) next
      rw [last] at h
      exact h
  have same : translate c (memOf t) (accessOf acc true) next =
      translate c m (accessOf acc true) next := by
    apply readSetLocal
    intro a ha i hi
    rw [update.1] at ha
    simp only [memOf, m, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [clean _ (tab _ ha i hi)]
  refine ⟨inScope_transport scope reg (by rw [same, update.1]) (fun x hx => ?_), ?_,
    by rw [same, update.1]; exact tab, reg, choice, clean, pref⟩
  · rw [mt]; exact bytes_some x hx
  · rw [same]
    obtain ⟨⟨p, w'⟩, he, eq⟩ := Option.map_eq_some_iff.mp update.2
    exact ⟨w', by rw [he]; exact congrArg (fun x => some (x,w')) eq⟩

end IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
end
