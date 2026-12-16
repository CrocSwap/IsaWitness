/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Translate
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DataAbort
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3ReadyRegs
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Fault.EntryEvents
public import IsaWitness.ModelIface.Step.Shims

/-!
# `ModelIface.Step.TwoRun.MemReadPair`: two-run pairing for aligned EL0 `Mem_read` (D1678)

Discharges the model-level two-run obligation for aligned EL0 GPR data loads (`Mem_read va n acc`
with `IsAligned__1 va n = true`, `n ∈ {1, 2, 4, 8}`, `acc.acctype = .AccessType_GPR`,
`DataLoadAcc acc`) by combining:
* `walkLeak_of_releaseControls` (C6-WALK): exact erased-event, `AddressDescriptor`, `choiceState`,
  and `choiceOcc` pairing for `AArch64_TranslateAddress`;
* `translateAddress` + `dataTranslation_cases`: singleton `alts = [alt]` and `memAccesses` =
  `accessesOf`, proving all walk read bytes lie in `R.reads` (hence public under `TablesPublic`);
* `physMemRead_exact`: the single `PhysMemRead` pushes one `.memRead pa n (some va) ak false` event
  independent of secret memory values, keeping `regs`, `mem`, `choiceState`, and `choiceOcc`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem bind_okS {ε α β : Type} {m : EStateM ε State α} {k : α → EStateM ε State β}
    {s t : State} {a : α} (h : m s = .ok a t) : (m >>= k) s = k a t := by
  simp only [bind, EStateM.bind, h]

private theorem readBytes_ok : ∀ (n addr : Nat) (s : State),
    (∀ i < n, ∃ b, s.mem.get? (addr + i) = some b) →
    ∃ v, (PreSail.readBytes n addr : SailM (BitVec (8 * n) × Option Bool)) s = .ok (v, none) s
  | 0, _, _, _ => ⟨default, rfl⟩
  | 1, addr, s, hp => by
    obtain ⟨b, hb⟩ := hp 0 (by omega)
    simp only [Nat.add_zero] at hb
    refine ⟨b, ?_⟩
    simp only [PreSail.readBytes, PreSail.readByte, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, Std.ExtHashMap.get?_eq_getElem?, pure, EStateM.pure] at hb ⊢
    rw [hb]; rfl
  | n + 2, addr, s, hp => by
    obtain ⟨b, hb⟩ := hp 0 (by omega)
    simp only [Nat.add_zero] at hb
    obtain ⟨vs, hvs⟩ := readBytes_ok (n + 1) (addr + 1) s (fun i hi => by
      have := hp (i + 1) (by omega)
      rwa [show addr + (i + 1) = addr + 1 + i by omega] at this)
    have hrb : (PreSail.readByte addr : SailM (BitVec 8)) s = .ok b s := by
      simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        pure, Std.ExtHashMap.get?_eq_getElem?] at hb ⊢
      rw [hb]; rfl
    exact ⟨(by omega : 8 * (n + 1) + 8 = 8 * (n + 2)) ▸ vs.append b, by
      simp only [PreSail.readBytes, bind, EStateM.bind, hrb, hvs, pure, EStateM.pure]⟩

/-! ## Helper: `u.addr ∈ R.reads` and `ReadsAgree` from `TablesPublic` -/

private theorem walkFrom_ok_mem_reads (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ fuel level base t lvl a d tp,
      (c.walkFrom m va fuel level base t).2 = .ok (lvl, a, d, tp) →
      a ∈ (c.walkFrom m va fuel level base t).1
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, level, base, t, lvl, a, d, tp, h => by
    unfold Cfg.walkFrom at h ⊢
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i hoor
      simp only [hoor]
      split at h
      · cases h
      · rename_i h0
        simp only [h0]
        split at h
        · rename_i h1
          simp only [h1]
          exact List.mem_cons_of_mem _ (walkFrom_ok_mem_reads c m va fuel (level + 1) _ _ lvl a d
            tp h)
        · rename_i h1
          simp only [h1]
          split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · cases h
                    exact List.mem_cons_self ..
          · cases h

private theorem translate_alt_update_addr_mem (c : Cfg) (m : PhysMem) (acc : Access)
    (va : BitVec 64) {alt : Alt} (halt : alt ∈ (translate c m acc va).alts) {u : LeafUpdate}
    (hu : alt.update = some u) : u.addr ∈ (translate c m acc va).reads := by
  unfold translate at halt ⊢
  split at halt
  · simp only [List.mem_singleton] at halt; subst halt; cases hu
  · rename_i hbad
    simp only [hbad]
    dsimp only at halt ⊢
    generalize hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = res at halt ⊢
    rcases res with ⟨reads, w⟩
    cases w with
    | error e =>
      simp only [List.mem_singleton] at halt; subst halt; cases hu
    | ok leaf =>
      rcases leaf with ⟨level, a, d, tp⟩
      have hmem : a ∈ reads := by
        have := walkFrom_ok_mem_reads c m va 4 c.startLevel c.tableBase0 {} level a d tp
          (by rw [hw])
        simpa only [hw] using this
      have ha : u.addr = a := by
        have hlu : ∀ af db, leafUpdate a d af db = some u → u.addr = a := by
          intro af db h
          unfold leafUpdate at h
          dsimp only at h
          let n1 : BitVec 64 := if af then d ||| (1#64 <<< 10) else d
          let n2 : BitVec 64 := if db then n1 &&& ~~~(1#64 <<< 7) else n1
          have h' : (if (n2 != d) = true then some { addr := a, old := d, new := n2 } else none) =
              some u := h
          by_cases hne : (n2 != d) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at h'
            subst h'; rfl
          · simp only [hne] at h'; cases h'
        have hfl : ∀ k, alt ∈
            ((if c.ha && !d.toNat.testBit 10 then [false, true] else [false]).flatMap
            fun af => (if k == FaultKind.alignment && (c.dbmWritable d.toNat && acc.write) then
              [false, true] else [false]).map fun db =>
              { outcome := Outcome.fault k level, update := leafUpdate a d af db : Alt }) →
            u.addr = a := by
          intro k hm
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨af, _, db, _, heq⟩ := hm
          subst heq; exact hlu af db hu
        dsimp only at halt
        by_cases h1 : (!acc.fetch && (c.attrs acc d.toNat).device && !acc.aligned) = true
        · rw [ite_eq_left h1] at halt; exact hfl .alignment halt
        · rw [ite_eq_right h1] at halt
          by_cases h2 :
              (acc.fetch && (c.attrs acc d.toNat).device && (c.el0Perms tp d.toNat).x) = true
          · rw [ite_eq_left h2] at halt
            rcases List.mem_append.mp halt with hm | hm
            · exact hfl .permission hm
            · cases List.mem_singleton.mp hm; exact hlu _ _ hu
          · rw [ite_eq_right h2] at halt
            by_cases h3 : ((if acc.fetch = true then !(c.el0Perms tp d.toNat).x
                else acc.read && !(c.el0Perms tp d.toNat).r ||
                  acc.write && !(c.el0Perms tp d.toNat).w) = true)
            · rw [ite_eq_left h3] at halt; exact hfl .permission halt
            · rw [ite_eq_right h3] at halt
              cases List.mem_singleton.mp halt; exact hlu _ _ hu
      rw [ha]
      exact hmem

private theorem readBytes_mem_of_memAccesses {evs : List Event} {R : Translate.Result}
    {u : Option LeafUpdate} (hacc : memAccesses evs = accessesOf R u)
    (hu : ∀ x, u = some x → x.addr ∈ R.reads) {pa : Nat}
    (hpa : pa ∈ evs.flatMap readBytes) : ∃ a ∈ R.reads, ∃ i < 8, pa = a + i := by
  rw [List.mem_flatMap] at hpa
  obtain ⟨e, he, hp⟩ := hpa
  cases e with
  | memRead addr n va ak tag =>
    simp only [readBytes, List.mem_range'] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hm : (false, addr, n) ∈ memAccesses evs := by
      unfold memAccesses
      rw [List.mem_filterMap]
      exact ⟨.memRead addr n va ak tag, he, rfl⟩
    rw [hacc] at hm
    unfold accessesOf at hm
    rw [List.mem_append] at hm
    rcases hm with hm | hm
    · rw [List.mem_map] at hm
      obtain ⟨a, ha, heq⟩ := hm
      cases heq
      exact ⟨addr, ha, i, hi, by omega⟩
    · cases hu' : u with
      | none => rw [hu'] at hm; simp at hm
      | some x =>
        rw [hu'] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Bool.false_eq_true, false_and, or_false] at hm
        obtain ⟨_, rfl, rfl⟩ := hm
        exact ⟨x.addr, hu x hu', i, hi, by omega⟩
  | _ => simp [readBytes] at hp

/-! ## Helper: exact single-run + paired-run stepping for draws and `PhysMemRead` -/

private theorem physMemRead_exact {ad : AddressDescriptor} {n : Nat} {acc : AccessDescriptor}
    {t : State} (reg : isMMIO ad.paddress.address.toNat = false)
    (hp : ∀ i < n, ∃ b, t.mem.get? (ad.paddress.address.toNat + i) = some b) :
    ∃ r, PhysMemRead ad n acc none t = .ok r
        { t with events := t.events.push (.memRead ad.paddress.address.toNat n
          (some ad.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false) } ∧
      IsFault__2 r.1 = false := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp reg
  have hG0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hG : ((n ≥b 4) && (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG0, Bool.and_false]
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  have hpmr : Runs (PhysMemRead ad n acc none) t (fun r t' =>
      t' = { t with events := t.events.push (.memRead ad.paddress.address.toNat n
        (some ad.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false) } ∧
      IsFault__2 r.1 = false) := by
    unfold PhysMemRead
    dsimp only
    refine Runs.ite (fun hc => absurd (hG.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
    refine Runs.ite (fun hc => absurd (hU.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
    obtain ⟨v, hv⟩ := readBytes_ok n ad.paddress.address.toNat
      { t with events := t.events.push (.memRead ad.paddress.address.toNat n
        (some ad.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false) } hp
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
    exact Runs.bind ⟨_, _, hrun, Runs.pure ⟨rfl, rfl⟩⟩
  obtain ⟨r, t', hok, rfl, hnf⟩ := hpmr
  exact ⟨r, hok, hnf⟩

theorem occ_pair {site : Nat} {s₁ s₂ : State} (hocc : s₁.choiceOcc = s₂.choiceOcc) :
    ∃ l t₁ t₂, (occLabel site : SailM ChoiceLabel) s₁ = .ok l t₁ ∧
      (occLabel site : SailM ChoiceLabel) s₂ = .ok l t₂ ∧
      Frame s₁ t₁ ∧ Frame s₂ t₂ ∧ t₁.choiceOcc = t₂.choiceOcc := by
  have h1 : (occLabel site : SailM ChoiceLabel) s₁ = .ok (nextLabel site s₁) (bumpState site s₁) :=
    rfl
  have h2 : (occLabel site : SailM ChoiceLabel) s₂ = .ok (nextLabel site s₂) (bumpState site s₂) :=
    rfl
  have hl : nextLabel site s₁ = nextLabel site s₂ := by
    unfold nextLabel; rw [hocc]
  refine ⟨nextLabel site s₁, bumpState site s₁, bumpState site s₂, h1, hl ▸ h2,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  unfold bumpState; simp only [hocc]

theorem undefBvAt_pair (l : ChoiceLabel) (n : Nat) {s₁ s₂ : State}
    (hcs : s₁.choiceState = s₂.choiceState) :
    ∃ v, undefined_bitvector_at l n s₁ = .ok v s₁ ∧
      undefined_bitvector_at l n s₂ = .ok v s₂ := by
  simp only [undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hcs]
  exact ⟨_, rfl, rfl⟩

theorem undefBool_pair (l : ChoiceLabel) {s₁ s₂ : State}
    (hcs : s₁.choiceState = s₂.choiceState) :
    ∃ v, undefined_bool_at l () s₁ = .ok v s₁ ∧
      undefined_bool_at l () s₂ = .ok v s₂ := by
  simp only [undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
    bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hcs]
  exact ⟨_, rfl, rfl⟩

theorem undefConstraint_pair (l : ChoiceLabel) {s₁ s₂ : State}
    (hcs : s₁.choiceState = s₂.choiceState) :
    ∃ v, undefined_Constraint l () s₁ = .ok v s₁ ∧
      undefined_Constraint l () s₂ = .ok v s₂ := by
  simp only [undefined_Constraint, internal_pick_at, PreSail.internal_pick_at, PreSail.chooseAt,
    bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hcs]
  exact ⟨_, rfl, rfl⟩

theorem undefPMRS_pair (l : ChoiceLabel) {s₁ s₂ : State}
    (hcs : s₁.choiceState = s₂.choiceState) :
    ∃ v, undefined_PhysMemRetStatus l () s₁ = .ok v s₁ ∧
      undefined_PhysMemRetStatus l () s₂ = .ok v s₂ := by
  simp only [undefined_PhysMemRetStatus, undefined_Fault, undefined_ErrorState,
    internal_pick_at, PreSail.internal_pick_at, undefined_bitvector_at,
    PreSail.undefined_bitvector_at, PreSail.chooseAt,
    bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, hcs]
  exact ⟨_, rfl, rfl⟩

/-! ## Core two-run theorem for aligned EL0 GPR `AArch64_MemSingle_read__1` -/

theorem memSingleRead_qty_pair
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop} (pair : Bool)
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (huregs : UserContentRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)
    (A : DataLoadAcc acc) (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (size5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hpairSize : pair = true → n = 8 ∨ n = 16)
    (qty : inQuantity16 va n)
    (backed : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n, ((applyUpdate c.ee s₂.mem alt.update).get? (pa + i)).isSome)) :
    ∃ v₁ t₁ v₂ t₂ es₁ es₂ alt,
      AArch64_MemSingle_read__1 va n acc true pair s₁ = .ok v₁ t₁ ∧
      AArch64_MemSingle_read__1 va n acc true pair s₂ = .ok v₂ t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = s₁.regs ∧ t₂.regs = s₂.regs ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt.update := by
  have nf : (accessOf acc true).fetch = false := by
    unfold accessOf; rcases A.data with h | h <;> rw [h] <;> rfl
  have sizeOk : ((n == 1) || ((n == 2) || ((n == 4) || ((n == 8) || (n == 16))))) = true := by
    rcases size5 with rfl | rfl | rfl | rfl | rfl <;> rfl
  have le16 : ((n : Int) ≤b 16) = true := by
    rcases size5 with rfl | rfl | rfl | rfl | rfl <;> rfl
  -- Step 1: initial draw (occLabel 1631 + undefBvAt)
  obtain ⟨l₀, p₁, p₂, hl₁, hl₂, f₁, f₂, hpocc⟩ := occ_pair (site := 1631) hocc
  obtain ⟨initV, hv₁, hv₂⟩ := undefBvAt_pair l₀ (Sail.Int.toNatChecked ((n : Int) * 8))
    (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm))
  have J₁ := inScope_same_regs_mem I₁ f₁.1 f₁.2.1
  have J₂ := inScope_same_regs_mem I₂ f₂.1 f₂.2.1
  have hmem₁ : memOf p₁ = memOf s₁ := by unfold memOf; rw [f₁.2.1]
  have hmem₂ : memOf p₂ = memOf s₂ := by unfold memOf; rw [f₂.2.1]
  -- Step 2: AArch64_TranslateAddress on both states
  obtain ⟨ad₁, m₁, htr₁, alt₁, halt₁, evs₁, hag₁, walk₁, hacc₁⟩ :=
    translateAddress J₁ (A.data.elim Or.inl (fun h => Or.inr (Or.inr h))) true (n : Int)
  obtain ⟨ad₂, m₂, htr₂, alt₂, halt₂, evs₂, hag₂, walk₂, _⟩ :=
    translateAddress J₂ (A.data.elim Or.inl (fun h => Or.inr (Or.inr h))) true (n : Int)
  have hdb₁ : leafBase acc (translate c (memOf p₁) (accessOf acc true) va) p₁ = p₁ := by
    unfold leafBase; split
    · exact regsAt_data (by rcases A.data with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  have hdb₂ : leafBase acc (translate c (memOf p₂) (accessOf acc true) va) p₂ = p₂ := by
    unfold leafBase; split
    · exact regsAt_data (by rcases A.data with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [hdb₁] at walk₁
  rw [hdb₂] at walk₂
  -- Walk reads agree on p₁ and p₂ (from TablesPublic + hmem)
  have hreadsAgree : ∀ pa ∈ (eventDelta p₁ m₁).flatMap readBytes, memOf p₁ pa = memOf p₂ pa := by
    intro pa hpa
    rw [eventDelta_of_appends walk₁.2.2.1] at hpa
    obtain ⟨a, ha, i, hi, rfl⟩ := readBytes_mem_of_memAccesses hacc₁
      (fun x hx => translate_alt_update_addr_mem c (memOf p₁) (accessOf acc true) va halt₁ hx) hpa
    rw [hmem₁] at ha
    rw [hmem₁, hmem₂]
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hmem (a + i) (htab a ha i hi)]
  -- Pair the two translations via walkLeak_of_releaseControls!
  have hWL := walkLeak_of_releaseControls (fun s =>
      runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (fun _ h => h)
  obtain ⟨_, hFI₁⟩ := cfgAt_facts I₁.cfg
  obtain ⟨_, hFJ₁⟩ := cfgAt_facts J₁.cfg
  have hcreg : c.regime = .Regime_EL20 := by
    have h1 := hFI₁.regime
    rw [hreg] at h1; exact Option.some.inj h1.symm
  have hrelp₁ : runVal (TranslationRegime EL0) p₁ = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get p₁.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get p₁.regs) = 0#1 :=
    ⟨hcreg ▸ hFJ₁.regime, f₁.1 ▸ hmde, f₁.1 ▸ hhde⟩
  obtain ⟨hadEq, hevEq, hmuregs, hmcs, hmocc, _⟩ :=
    hWL p₁ p₂ va acc true (n : Int) ad₁ ad₂ m₁ m₂ hrelp₁ (f₁.1 ▸ htlb) (f₁.1 ▸ hrme) I₁.el0
      (f₁.1.symm ▸ f₂.1.symm ▸ huregs) (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hpocc
      htr₁ htr₂ hreadsAgree
  subst hadEq
  rw [eventDelta_of_appends walk₁.2.2.1, eventDelta_of_appends walk₂.2.2.1] at hevEq
  -- Identify alt₁ = alt₂ via singleton alts (and same translate on memOf p₁ / memOf p₂)
  simp only [hmem₁] at halt₁
  have htrMemEq : translate c (memOf s₂) (accessOf acc true) va =
      translate c (memOf s₁) (accessOf acc true) va := by
    refine readSetLocal c (accessOf acc true) va (memOf s₁) (memOf s₂) fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hmem (a + i) (htab a ha i hi)]
  rw [hmem₂, htrMemEq] at halt₂
  obtain ⟨pa, attrs, ng, gp, hok₁, hregMMIO, hwrap, hpres₁, hpres₂⟩ := backed alt₁ halt₁
  have haltEq : alt₂ = alt₁ := by
    rcases dataTranslation_cases c (memOf s₁) (accessOf acc true) va nf with
      ⟨alt₀, _, _, _, _, hsing, _⟩ | hfaults
    · rw [hsing, List.mem_singleton] at halt₁ halt₂
      exact halt₂.trans halt₁.symm
    · obtain ⟨k, l, hf⟩ := hfaults alt₁ halt₁
      rw [hok₁] at hf; cases hf
  rw [haltEq] at walk₂
  rw [hok₁] at hag₁
  obtain ⟨_, hst₁, hpa₁, _, _⟩ := hag₁
  have hnoFault : IsFault ad₁ = false := by unfold IsFault; rw [hst₁]; rfl
  -- Step 3: post-translation draws (seed bool, transferAtomic = true, initStatus)
  obtain ⟨l₁, b₁, b₂, hlb₁, hlb₂, fb₁, fb₂, hbocc⟩ := occ_pair (site := 1632) hmocc
  obtain ⟨seed, hsd₁, hsd₂⟩ := undefBool_pair l₁ (fb₁.2.2.2.1.trans (hmcs.trans fb₂.2.2.2.1.symm))
  let isAtomic : Bool :=
    if ((ad₁.memattrs.memtype == .MemType_Normal) && (ad₁.memattrs.inner.attrs == MemAttr_WB)) &&
        (ad₁.memattrs.outer.attrs == MemAttr_WB) then true
    else if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc) then true
    else !pair
  have hta : ∀ st : State, transferAtomic va ad₁ acc true pair seed st = .ok isAtomic st := by
    intro st
    unfold transferAtomic isAtomic
    split
    · rfl
    · split
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
      · rfl
  obtain ⟨l₂, q₁, q₂, hlc₁, hlc₂, fc₁, fc₂, hqocc⟩ := occ_pair (site := 1633) hbocc
  obtain ⟨initSt, hqs₁, hqs₂⟩ := undefPMRS_pair l₂
    (fc₁.2.2.2.1.trans (fb₁.2.2.2.1.trans (hmcs.trans (fb₂.2.2.2.1.symm.trans fc₂.2.2.2.1.symm))))
  have hfr₁ : Frame m₁ q₁ := fb₁.trans fc₁
  have hfr₂ : Frame m₂ q₂ := fb₂.trans fc₂
  have hpos : 0 < n := by rcases size5 with rfl | rfl | rfl | rfl | rfl <;> omega
  have hprefix : ∀ (s p m b q : State) (evs : List Event)
      (f : Frame s p) (M : MemPremises s) (I : InScope s va acc c)
      (walk : FrameUpd c.ee p m evs alt₁.update)
      (hl : (occLabel 1631 : SailM ChoiceLabel) s = .ok l₀ p)
      (hv : undefined_bitvector_at l₀ (Sail.Int.toNatChecked ((n : Int) * 8)) p = .ok initV p)
      (htr : AArch64_TranslateAddress va acc true (n : Int) p = .ok ad₁ m)
      (hlb : (occLabel 1632 : SailM ChoiceLabel) m = .ok l₁ b)
      (hsd : undefined_bool_at l₁ () b = .ok seed b)
      (hlc : (occLabel 1633 : SailM ChoiceLabel) b = .ok l₂ q)
      (hqs : undefined_PhysMemRetStatus l₂ () q = .ok initSt q),
      AArch64_MemSingle_read__1 va n acc true pair s =
        readSinglePhysical ad₁ n acc true pair isAtomic initSt
          (Sail.BitVec.castWidth (m := n * 8) initV) q := by
    intro s p m b q evs f M I walk hl hv htr hlb hsd hlc hqs
    unfold AArch64_MemSingle_read__1
    rw [bind_okS (show ArmFull.assert _ _ s = .ok () s by rw [sizeOk]; rfl)]
    rw [bind_okS (show (do let l ← occLabel 1631; Sail.BitVec.castWidth (m := n * 8) <$>
        undefined_bitvector_at l (Sail.Int.toNatChecked ((n : Int) * 8))) s =
        .ok (Sail.BitVec.castWidth initV) p by
      simp only [bind, EStateM.bind, hl, Functor.map, EStateM.map, hv])]
    rw [bind_okS (show HaveLSE2Ext () p = .ok true p by
      rw [HaveLSE2Ext, feature_run, f.1, M.lse2])]
    simp only [↓reduceIte]
    rw [bind_okS (show (do let v ← AllInAlignedQuantity va n 16; ArmFull.assert v _) p = .ok () p by
      unfold AllInAlignedQuantity
      simp only [bind_assoc]
      rw [bind_okS (show ArmFull.assert _ _ p = .ok () p by rw [le16]; rfl)]
      simp only [bind, EStateM.bind, pure, EStateM.pure]
      unfold inQuantity16 at qty
      rw [qty]; rfl)]
    rw [bind_okS (show (do let e ← HaveMTE2Ext (); pure (e && acc.tagchecked)) p = .ok false p by
      rw [bind_okS (show HaveMTE2Ext () p = .ok false p by
        rw [HaveMTE2Ext, feature_run, f.1, M.noMTE2])]; rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [bind_okS htr]
    simp only [hnoFault, Bool.false_eq_true, ↓reduceIte]
    have hmregs : m.regs = s.regs := walk.1.trans f.1
    rw [bind_okS (show HaveTME () m = .ok (featureAt m.regs .FEAT_TME) m by
      rw [HaveTME, feature_run])]
    simp only [I.plain.1, Bool.false_eq_true, ↓reduceIte, pure_bind, ite_self]
    rw [bind_okS (show (do let e ← HaveMTE2Ext (); pure (e && acc.tagchecked)) m = .ok false m by
      rw [bind_okS (show HaveMTE2Ext () m = .ok false m by
        rw [HaveMTE2Ext, feature_run, hmregs, M.noMTE2])]; rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_okS (show readReg Register.SPESampleInFlight m = .ok false m by
      exact congrArg (fun b => EStateM.Result.ok b m) (hmregs ▸ I.noSPE))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_okS (show (do let l ← occLabel 1632; undefined_bool_at l ()) m = .ok seed b by
      simp only [bind, EStateM.bind, hlb, hsd])]
    change (transferAtomic va ad₁ acc true pair seed >>= _) b = _
    rw [bind_okS (hta b)]
    rw [bind_okS (show (do let l ← occLabel 1633; undefined_PhysMemRetStatus l ()) b =
        .ok initSt q by simp only [bind, EStateM.bind, hlc, hqs])]
    rfl
  have hp₁ := hprefix s₁ p₁ m₁ b₁ q₁ evs₁ f₁ M₁ I₁ walk₁ hl₁ hv₁ htr₁ hlb₁ hsd₁ hlc₁ hqs₁
  have hp₂ := hprefix s₂ p₂ m₂ b₂ q₂ evs₂ f₂ M₂ I₂ walk₂ hl₂ hv₂ htr₂ hlb₂ hsd₂ hlc₂ hqs₂
  cases hat : isAtomic
  · -- isAtomic = false implies pair = true (so n = 8 ∨ n = 16): two half-width PhysMemReads
    have hpairT : pair = true := by
      cases pair
      · exfalso; simp only [isAtomic, Bool.not_false, ite_self] at hat; cases hat
      · rfl
    have h816 : n = 8 ∨ n = 16 := hpairSize hpairT
    subst hpairT
    obtain ⟨l₃, u₁, u₂, hld₁, hld₂, fd₁, fd₂, huocc⟩ := occ_pair (site := 1634) hqocc
    obtain ⟨dv, hdv₁, hdv₂⟩ := undefBvAt_pair l₃ (Sail.Int.toNatChecked ((n / 2 : Nat) * 8))
      (fd₁.2.2.2.1.trans (hfr₁.2.2.2.1.trans (hmcs.trans
        (hfr₂.2.2.2.1.symm.trans fd₂.2.2.2.1.symm))))
    obtain ⟨l₄, w₁, w₂, hle₁, hle₂, fe₁, fe₂, hwocc⟩ := occ_pair (site := 1635) huocc
    obtain ⟨ev, hev_v₁, hev_v₂⟩ := undefBvAt_pair l₄ (Sail.Int.toNatChecked ((n / 2 : Nat) * 8))
      (fe₁.2.2.2.1.trans (fd₁.2.2.2.1.trans (hfr₁.2.2.2.1.trans (hmcs.trans
        (hfr₂.2.2.2.1.symm.trans (fd₂.2.2.2.1.symm.trans fe₂.2.2.2.1.symm))))))
    have hfw₁ : Frame m₁ w₁ := hfr₁.trans (fd₁.trans fe₁)
    have hfw₂ : Frame m₂ w₂ := hfr₂.trans (fd₂.trans fe₂)
    have hhalfPos : 0 < n / 2 := by rcases h816 with rfl | rfl <;> omega
    have hregL : isMMIO ad₁.paddress.address.toNat = false := by
      rw [hpa₁]; simpa only [Nat.add_zero] using hregMMIO 0 hpos
    let adH : AddressDescriptor := advancePhysical ad₁ (n / 2)
    have hpaH : adH.paddress.address.toNat = pa + n / 2 := by
      unfold adH advancePhysical
      simp only [Sail.BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt, hpa₁]
      rcases h816 with rfl | rfl <;> omega
    have hregH : isMMIO adH.paddress.address.toNat = false := by
      rw [hpaH]; exact hregMMIO (n / 2) (by rcases h816 with rfl | rfl <;> omega)
    have hprL₁ : ∀ i < n / 2, ∃ b, w₁.mem.get? (ad₁.paddress.address.toNat + i) = some b := by
      rw [hfw₁.2.1, walk₁.2.1, f₁.2.1, hpa₁]
      intro i hi; exact Option.isSome_iff_exists.mp (hpres₁ i (by omega))
    have hprL₂ : ∀ i < n / 2, ∃ b, w₂.mem.get? (ad₁.paddress.address.toNat + i) = some b := by
      rw [hfw₂.2.1, walk₂.2.1, f₂.2.1, hpa₁]
      intro i hi; exact Option.isSome_iff_exists.mp (hpres₂ i (by omega))
    obtain ⟨rL₁, hpmrL₁, hnfL₁⟩ := physMemRead_exact (acc := acc) hregL hprL₁
    obtain ⟨rL₂, hpmrL₂, hnfL₂⟩ := physMemRead_exact (acc := acc) hregL hprL₂
    let rdEvL : Event := .memRead ad₁.paddress.address.toNat (n / 2) (some ad₁.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) false
    let w₁' : State := { w₁ with events := w₁.events.push rdEvL }
    let w₂' : State := { w₂ with events := w₂.events.push rdEvL }
    have hprH₁ : ∀ i < n / 2, ∃ b, w₁'.mem.get? (adH.paddress.address.toNat + i) = some b := by
      change ∀ i < n / 2, ∃ b, w₁.mem.get? (adH.paddress.address.toNat + i) = some b
      rw [hfw₁.2.1, walk₁.2.1, f₁.2.1, hpaH]
      intro i hi
      simpa only [Nat.add_assoc] using Option.isSome_iff_exists.mp (hpres₁ (n / 2 + i) (by
        rcases h816 with rfl | rfl <;> omega))
    have hprH₂ : ∀ i < n / 2, ∃ b, w₂'.mem.get? (adH.paddress.address.toNat + i) = some b := by
      change ∀ i < n / 2, ∃ b, w₂.mem.get? (adH.paddress.address.toNat + i) = some b
      rw [hfw₂.2.1, walk₂.2.1, f₂.2.1, hpaH]
      intro i hi
      simpa only [Nat.add_assoc] using Option.isSome_iff_exists.mp (hpres₂ (n / 2 + i) (by
        rcases h816 with rfl | rfl <;> omega))
    obtain ⟨rH₁, hpmrH₁, hnfH₁⟩ := physMemRead_exact (acc := acc) hregH hprH₁
    obtain ⟨rH₂, hpmrH₂, hnfH₂⟩ := physMemRead_exact (acc := acc) hregH hprH₂
    let rdEvH : Event := .memRead adH.paddress.address.toNat (n / 2) (some adH.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) false
    have hpairRun : ∀ (q u w : State)
        (rL rH : PhysMemRetStatus × BitVec (8 * (n / 2)))
        (hld : (occLabel 1634 : SailM ChoiceLabel) q = .ok l₃ u)
        (hdv : undefined_bitvector_at l₃ (Sail.Int.toNatChecked ((n / 2 : Nat) * 8)) u = .ok dv u)
        (hle : (occLabel 1635 : SailM ChoiceLabel) u = .ok l₄ w)
        (hev : undefined_bitvector_at l₄ (Sail.Int.toNatChecked ((n / 2 : Nat) * 8)) w = .ok ev w)
        (hL : PhysMemRead ad₁ (n / 2) acc none w = .ok rL { w with events := w.events.push rdEvL })
        (hH : PhysMemRead adH (n / 2) acc none { w with events := w.events.push rdEvL } =
          .ok rH { w with events := (w.events.push rdEvL).push rdEvH })
        (hnL : IsFault__2 rL.1 = false) (hnH : IsFault__2 rH.1 = false),
        ∃ v, readSinglePhysical ad₁ n acc true true false initSt
          (Sail.BitVec.castWidth (m := n * 8) initV) q =
          .ok v { w with events := (w.events.push rdEvL).push rdEvH } := by
      intro q u w rL rH hld hdv hle hev hL hH hnL hnH
      rw [transferRead_eq ad₁ n acc true true false initSt _ hpos (fun _ => h816)]
      unfold transferRead
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_self]
      have hpairOK : (n == 8 || n == 16) = true := by rcases h816 with rfl | rfl <;> rfl
      rw [bind_okS (show ArmFull.assert _ _ q = .ok () q by rw [hpairOK]; rfl)]
      rw [bind_okS (show (do let l ← occLabel 1634; Sail.BitVec.castWidth (m := n / 2 * 8) <$>
          undefined_bitvector_at l (Sail.Int.toNatChecked ((n / 2 : Nat) * 8))) q =
          .ok (Sail.BitVec.castWidth dv) u by
        simp only [bind, EStateM.bind, hld, Functor.map, EStateM.map, hdv])]
      rw [bind_okS (show (do let l ← occLabel 1635; Sail.BitVec.castWidth (m := n / 2 * 8) <$>
          undefined_bitvector_at l (Sail.Int.toNatChecked ((n / 2 : Nat) * 8))) u =
          .ok (Sail.BitVec.castWidth ev) w by
        simp only [bind, EStateM.bind, hle, Functor.map, EStateM.map, hev])]
      unfold physicalReadHalves physicalReadWord
      dsimp only [adH] at hH
      simp only [bind, EStateM.bind, hL, hnL, Bool.false_eq_true, ↓reduceIte, hH, hnH,
        pure, EStateM.pure]
      exact ⟨_, rfl⟩
    obtain ⟨v₁, hv₁'⟩ := hpairRun q₁ u₁ w₁ rL₁ rH₁ hld₁ hdv₁ hle₁ hev_v₁ hpmrL₁ hpmrH₁ hnfL₁ hnfH₁
    obtain ⟨v₂, hv₂'⟩ := hpairRun q₂ u₂ w₂ rL₂ rH₂ hld₂ hdv₂ hle₂ hev_v₂ hpmrL₂ hpmrH₂ hnfL₂ hnfH₂
    rw [hat] at hp₁ hp₂
    refine ⟨v₁, { w₁ with events := (w₁.events.push rdEvL).push rdEvH },
      v₂, { w₂ with events := (w₂.events.push rdEvL).push rdEvH },
      evs₁ ++ [rdEvL, rdEvH], evs₂ ++ [rdEvL, rdEvH], alt₁,
      hp₁.trans hv₁', hp₂.trans hv₂', ?_, ?_, ?_,
      hfw₁.1.trans (walk₁.1.trans f₁.1), hfw₂.1.trans (walk₂.1.trans f₂.1),
      hfw₁.2.2.2.1.trans (walk₁.2.2.2.1.trans f₁.2.2.2.1),
      hfw₂.2.2.2.1.trans (walk₂.2.2.2.1.trans f₂.2.2.2.1),
      hwocc, halt₁, hfw₁.2.1.trans (walk₁.2.1.trans (by rw [f₁.2.1])),
      hfw₂.2.1.trans (walk₂.2.1.trans (by rw [f₂.2.1]))⟩
    · simp only [Array.toList_push, hfw₁.2.2.1, walk₁.2.2.1, f₁.2.2.1, List.append_assoc,
        List.singleton_append]
    · simp only [Array.toList_push, hfw₂.2.2.1, walk₂.2.2.1, f₂.2.2.1, List.append_assoc,
        List.singleton_append]
    · simp only [List.map_append, hevEq]
  · -- isAtomic = true: single full-width PhysMemRead
    have hreg₀ : isMMIO ad₁.paddress.address.toNat = false := by
      rw [hpa₁]; simpa only [Nat.add_zero] using hregMMIO 0 hpos
    have hpr₁ : ∀ i < n, ∃ b, q₁.mem.get? (ad₁.paddress.address.toNat + i) = some b := by
      rw [hfr₁.2.1, walk₁.2.1, f₁.2.1, hpa₁]
      intro i hi; exact Option.isSome_iff_exists.mp (hpres₁ i hi)
    have hpr₂ : ∀ i < n, ∃ b, q₂.mem.get? (ad₁.paddress.address.toNat + i) = some b := by
      rw [hfr₂.2.1, walk₂.2.1, f₂.2.1, hpa₁]
      intro i hi; exact Option.isSome_iff_exists.mp (hpres₂ i hi)
    obtain ⟨r₁, hpmr₁, hnf₁⟩ := physMemRead_exact (acc := acc) hreg₀ hpr₁
    obtain ⟨r₂, hpmr₂, hnf₂⟩ := physMemRead_exact (acc := acc) hreg₀ hpr₂
    let rdEv : Event := .memRead ad₁.paddress.address.toNat n (some ad₁.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) false
    rw [hat] at hp₁ hp₂
    have hsingleRun : ∀ (q : State) (r : PhysMemRetStatus × BitVec (8 * n)),
        PhysMemRead ad₁ n acc none q = .ok r { q with events := q.events.push rdEv } →
        IsFault__2 r.1 = false →
        readSinglePhysical ad₁ n acc true pair true initSt
          (Sail.BitVec.castWidth (m := n * 8) initV) q =
          .ok (Sail.BitVec.castWidth r.2) { q with events := q.events.push rdEv } := by
      intro q r hpmr hnf
      unfold readSinglePhysical
      simp only [↓reduceIte, bind, EStateM.bind, Functor.map, EStateM.map, hpmr, hnf,
        Bool.false_eq_true, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
    refine ⟨Sail.BitVec.castWidth r₁.2, { q₁ with events := q₁.events.push rdEv },
      Sail.BitVec.castWidth r₂.2, { q₂ with events := q₂.events.push rdEv },
      evs₁ ++ [rdEv], evs₂ ++ [rdEv], alt₁,
      hp₁.trans (hsingleRun q₁ r₁ hpmr₁ hnf₁), hp₂.trans (hsingleRun q₂ r₂ hpmr₂ hnf₂), ?_, ?_, ?_,
      hfr₁.1.trans (walk₁.1.trans f₁.1), hfr₂.1.trans (walk₂.1.trans f₂.1),
      hfr₁.2.2.2.1.trans (walk₁.2.2.2.1.trans f₁.2.2.2.1),
      hfr₂.2.2.2.1.trans (walk₂.2.2.2.1.trans f₂.2.2.2.1),
      hqocc, halt₁, hfr₁.2.1.trans (walk₁.2.1.trans (by rw [f₁.2.1])),
      hfr₂.2.1.trans (walk₂.2.1.trans (by rw [f₂.2.1]))⟩
    · simp only [Array.toList_push, hfr₁.2.2.1, walk₁.2.2.1, f₁.2.2.1, List.append_assoc]
    · simp only [Array.toList_push, hfr₂.2.2.1, walk₂.2.2.1, f₂.2.2.1, List.append_assoc]
    · simp only [List.map_append, hevEq]

theorem memSingleRead_aligned_pair
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop}
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (huregs : UserContentRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)
    (A : DataLoadAcc acc) (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (haligned : isAligned va n = true)
    (backed : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n, ((applyUpdate c.ee s₂.mem alt.update).get? (pa + i)).isSome)) :
    ∃ v₁ t₁ v₂ t₂ es₁ es₂ alt,
      AArch64_MemSingle_read__1 va n acc true false s₁ = .ok v₁ t₁ ∧
      AArch64_MemSingle_read__1 va n acc true false s₂ = .ok v₂ t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = s₁.regs ∧ t₂.regs = s₂.regs ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt.update := by
  have size5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    rcases size with rfl | rfl | rfl | rfl <;> simp
  exact memSingleRead_qty_pair false hreg hmde hhde htlb hrme huregs hcs hocc hmem htab I₁ I₂
    A M₁ M₂ size5 (fun h => nomatch h) (inQuantity16_of_aligned size5 haligned) backed

/-! ## Top-level two-run theorem for aligned EL0 GPR `Mem_read` -/

theorem memRead_aligned_pair
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop}
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (huregs : UserContentRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)
    (A : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (haligned : isAligned va n = true)
    (backed : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n, ((applyUpdate c.ee s₂.mem alt.update).get? (pa + i)).isSome)) :
    ∃ v₁ t₁ v₂ t₂ es₁ es₂ alt,
      Mem_read va n acc s₁ = .ok v₁ t₁ ∧
      Mem_read va n acc s₂ = .ok v₂ t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = s₁.regs ∧ t₂.regs = s₂.regs ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt.update := by
  have size5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    rcases size with rfl | rfl | rfl | rfl <;> simp
  have sizeOk : ((n == 1) || ((n == 2) || ((n == 4) || ((n == 8) || (n == 16))))) = true := by
    rcases size with rfl | rfl | rfl | rfl <;> rfl
  have al : IsAligned__1 va (n : Int) = true :=
    isAligned1_of va n (by omega) (by unfold isAligned at haligned; simpa using haligned)
  have qty : inQuantity16 va n := inQuantity16_of_aligned size5 haligned
  have le16 : ((n : Int) ≤b 16) = true := by
    rcases size with rfl | rfl | rfl | rfl <;> rfl
  have not16 : (n == 16) = false := by rcases size with rfl | rfl | rfl | rfl <;> rfl
  -- Two prefix draws in Mem_read__2
  obtain ⟨l₁, u₁, u₂, hl₁, hl₂, fu₁, fu₂, huocc⟩ := occ_pair (site := 1640) hocc
  obtain ⟨_, hv₁, hv₂⟩ := undefConstraint_pair l₁
    (fu₁.2.2.2.1.trans (hcs.trans fu₂.2.2.2.1.symm))
  obtain ⟨l₂, q₁, q₂, hw₁, hw₂, fw₁, fw₂, hqocc⟩ := occ_pair (site := 1641) huocc
  obtain ⟨_, hq₁, hq₂⟩ := undefBvAt_pair l₂ (Sail.Int.toNatChecked ((n : Int) * 8))
    (fw₁.2.2.2.1.trans (fu₁.2.2.2.1.trans (hcs.trans (fu₂.2.2.2.1.symm.trans fw₂.2.2.2.1.symm))))
  have f₁ : Frame s₁ q₁ := fu₁.trans fw₁
  have f₂ : Frame s₂ q₂ := fu₂.trans fw₂
  have M₁' : MemPremises q₁ :=
    ⟨f₁.1 ▸ M₁.lse2, f₁.1 ▸ M₁.noMTE2,
      (runVal_regs (alignmentEnforced_det s₁ I₁.execEL0) f₁.1).trans M₁.noAlignCheck⟩
  have M₂' : MemPremises q₂ :=
    ⟨f₂.1 ▸ M₂.lse2, f₂.1 ▸ M₂.noMTE2,
      (runVal_regs (alignmentEnforced_det s₂ I₂.execEL0) f₂.1).trans M₂.noAlignCheck⟩
  have hmem₁ : memOf q₁ = memOf s₁ := by unfold memOf; rw [f₁.2.1]
  have hmem₂ : memOf q₂ = memOf s₂ := by unfold memOf; rw [f₂.2.1]
  obtain ⟨val₁, t₁, val₂, t₂, es₁, es₂, alt, hs₁, hs₂, hev₁, hev₂, heveq, hr₁, hr₂,
      hcs₁, hcs₂, hocc', halt, htm₁, htm₂⟩ :=
    memSingleRead_aligned_pair
      (by
        obtain ⟨_, hFI₁⟩ := cfgAt_facts I₁.cfg
        obtain ⟨_, hFQ₁⟩ := cfgAt_facts (inScope_same_regs_mem I₁ f₁.1 f₁.2.1).cfg
        have hcreg : c.regime = .Regime_EL20 := by
          have h1 := hFI₁.regime
          rw [hreg] at h1; exact Option.some.inj h1.symm
        exact hcreg ▸ hFQ₁.regime)
      (f₁.1 ▸ hmde) (f₁.1 ▸ hhde)
      (f₁.1 ▸ htlb) (f₁.1 ▸ hrme) (f₁.1.symm ▸ f₂.1.symm ▸ huregs)
      (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hqocc
      (fun pa hp => by rw [f₁.2.1, f₂.2.1]; exact hmem pa hp)
      (by rw [hmem₁]; exact htab)
      (inScope_same_regs_mem I₁ f₁.1 f₁.2.1) (inScope_same_regs_mem I₂ f₂.1 f₂.2.1)
      A M₁' M₂' size haligned
      (by rw [hmem₁, f₁.2.1, f₂.2.1]; exact backed)
  -- BigEndian on t₁ and t₂
  have hbe₁ := LdstKit.bigEndian_run t₁ ((hr₁.trans f₁.1) ▸ I₁.execEL0)
    ((hr₁.trans f₁.1) ▸ I₁.aarch64) ((hr₁.trans f₁.1) ▸ I₁.noA32) ((hr₁.trans f₁.1) ▸ I₁.aa64el0)
  have hbe₂ := LdstKit.bigEndian_run t₂ ((hr₂.trans f₂.1) ▸ I₂.execEL0)
    ((hr₂.trans f₂.1) ▸ I₂.aarch64) ((hr₂.trans f₂.1) ▸ I₂.noA32) ((hr₂.trans f₂.1) ▸ I₂.aa64el0)
  have hbf₁ := frame_bigEndState t₁
  have hbf₂ := frame_bigEndState t₂
  have hbeocc : (LdstKit.bigEndState t₁).choiceOcc = (LdstKit.bigEndState t₂).choiceOcc := by
    have hregSites : LdstKit.regime0Sites t₁.regs = LdstKit.regime0Sites t₂.regs := by
      have hu : UserContentRegsEq t₁.regs t₂.regs := by
        rw [hr₁, hr₂, f₁.1, f₂.1]; exact huregs
      unfold UserContentRegsEq at hu
      rw [hu]
      unfold LdstKit.regime0Sites
      simp only [userContentOf, Register.SPSR_EL1, Register.SPSR_EL2,
        Register.TPIDR_EL0, Register.TPIDR2_EL0]
      rfl
    have hbump : ∀ (k : Nat) (a b : State), a.choiceOcc = b.choiceOcc →
        (bumpState k a).choiceOcc = (bumpState k b).choiceOcc := by
      intro k a b h
      unfold bumpState; simp only [h]
    have hskip : ∀ (ks : List Nat) (a b : State), a.choiceOcc = b.choiceOcc →
        (skipState ks a).choiceOcc = (skipState ks b).choiceOcc := by
      intro ks
      induction ks with
      | nil => intro a b h; exact h
      | cons k ks ih =>
        intro a b h
        exact ih (bumpState k a) (bumpState k b) (hbump k a b h)
    unfold LdstKit.bigEndState
    rw [hregSites]
    exact hbump 667 _ _ (hskip _ _ _ (hbump 739 t₁ t₂ hocc'))
  have hmr2_run : ∀ (s u q t : State) (cVal : Constraint)
      (bVal : BitVec (Sail.Int.toNatChecked ((n : Int) * 8)))
      (val : BitVec (n * 8)) (f : Frame s q) (M : MemPremises s)
      (hl : (occLabel 1640 : SailM ChoiceLabel) s = .ok l₁ u)
      (hv : undefined_Constraint l₁ () u = .ok cVal u)
      (hw : (occLabel 1641 : SailM ChoiceLabel) u = .ok l₂ q)
      (hq : undefined_bitvector_at l₂ (Sail.Int.toNatChecked ((n : Int) * 8)) q = .ok bVal q)
      (hs : AArch64_MemSingle_read__1 va n acc true false q = .ok val t)
      (hbe : BigEndian AccessType.AccessType_GPR t = .ok (LdstKit.bigEnd t.regs)
        (LdstKit.bigEndState t)),
      ∃ v, Mem_read va n acc s = .ok v (LdstKit.bigEndState t) := by
    intro s u q t cVal bVal val f M hl hv hw hq hs hbe
    have h2 : ∃ v, Mem_read__2 va n acc false false s = .ok v (LdstKit.bigEndState t) := by
      unfold Mem_read__2
      dsimp only
      rw [bind_okS (show (do let l ← occLabel 1640; undefined_Constraint l ()) s = .ok cVal u by
        simp only [bind, EStateM.bind, hl, hv])]
      rw [bind_okS (show (do let l ← occLabel 1641; Sail.BitVec.castWidth (m := n * 8) <$>
          undefined_bitvector_at l (Sail.Int.toNatChecked ((n : Int) * 8))) u =
          .ok (Sail.BitVec.castWidth bVal) q by
        simp only [bind, EStateM.bind, hw, Functor.map, EStateM.map, hq])]
      simp only [Bool.false_eq_true, ↓reduceIte, al, Bool.not_true, Bool.false_and, Bool.and_false,
        not16, pure_bind]
      have hlse : (HaveLSE2Ext () >>= fun b =>
          if b then AllInAlignedQuantity va (↑n) 16 else pure false) q = .ok true q := by
        rw [bind_okS (show HaveLSE2Ext () q = .ok true q by
          rw [HaveLSE2Ext, feature_run, f.1, M.lse2])]
        simp only [↓reduceIte]
        unfold AllInAlignedQuantity
        rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16)
          "sail-inputs/03-v8_base.sail:22745.28-22745.29" q = .ok () q by rw [le16]; rfl)]
        unfold inQuantity16 at qty
        exact congrArg (fun b => EStateM.Result.ok b q) qty
      have hsingle : ((HaveLSE2Ext () >>= fun b =>
            if b then AllInAlignedQuantity va (↑n) 16 else pure false) >>= fun w =>
          if w then Sail.BitVec.castWidth (m := n * 8) <$>
            AArch64_MemSingle_read__1 va n acc true false
          else Sail.BitVec.castWidth (m := n * 8) <$>
            AArch64_MemSingle_read__1 va n acc true false) q =
          .ok (Sail.BitVec.castWidth (m := n * 8) val) t := by
        rw [bind_okS hlse]; simp only [↓reduceIte, Functor.map, EStateM.map, hs]
      rw [bind_okS hsingle, gpr, bind_okS hbe]
      exact ⟨_, rfl⟩
    obtain ⟨v, hv2⟩ := h2
    refine ⟨Sail.BitVec.castWidth v, ?_⟩
    unfold Mem_read
    rw [bind_okS (show ArmFull.assert _ _ s = .ok () s by
      rcases size with rfl | rfl | rfl | rfl <;> rfl)]
    simp only [Functor.map, EStateM.map, hv2]
  obtain ⟨out₁, hmr₁⟩ := hmr2_run s₁ u₁ q₁ t₁ _ _ val₁ f₁ M₁ hl₁ hv₁ hw₁ hq₁ hs₁ hbe₁
  obtain ⟨out₂, hmr₂⟩ := hmr2_run s₂ u₂ q₂ t₂ _ _ val₂ f₂ M₂ hl₂ hv₂ hw₂ hq₂ hs₂ hbe₂
  refine ⟨out₁, LdstKit.bigEndState t₁, out₂, LdstKit.bigEndState t₂, es₁, es₂, alt, hmr₁, hmr₂,
    ?_, ?_, heveq, hbf₁.1.trans (hr₁.trans f₁.1), hbf₂.1.trans (hr₂.trans f₂.1),
    hbf₁.2.2.2.1.trans (hcs₁.trans f₁.2.2.2.1), hbf₂.2.2.2.1.trans (hcs₂.trans f₂.2.2.2.1),
    hbeocc, by rw [← hmem₁]; exact halt,
    hbf₁.2.1.trans (htm₁.trans (by rw [f₁.2.1])),
    hbf₂.2.1.trans (htm₂.trans (by rw [f₂.2.1]))⟩
  · rw [hbf₁.2.2.1, hev₁, f₁.2.2.1]
  · rw [hbf₂.2.2.1, hev₂, f₂.2.2.1]

/-! ## Data-abort fault branch for aligned EL0 GPR `Mem_read` (D1678 WS4, MED-1a) -/

/-- Exception-entry premises for a faulting EL0 data load
(matching `S3DataAbort.dataAbort_take_log`). -/
structure DataAbortReady (s : State) : Prop where
  phase : IsaWitness.Std.UserView.CycleExecReady s
  lcfg : IsaWitness.Std.Exception.EntryLivenessConfig s.regs
  noTme : featureAt s.regs .FEAT_TME = false
  noNv2 : featureAt s.regs .FEAT_NV2 = false
  notT16 : s.regs.«__ThisInstrEnc» ≠ .__T16

theorem dataAbortReady_of_regs_eq {s t : State} (h : t.regs = s.regs) (d : DataAbortReady s) :
    DataAbortReady t where
  phase := IsaWitness.ModelIface.Step.S3ReadyRegs.cycleExecReady_sameRegs_pf h d.phase
  lcfg := h ▸ d.lcfg
  noTme := h ▸ d.noTme
  noNv2 := h ▸ d.noNv2
  notT16 := h ▸ d.notT16

/-- Fault-branch two-run theorem for aligned EL0 GPR `AArch64_MemSingle_read__1`: when translation
faults on public page tables, both runs compute the exact same `AddressDescriptor` (hence the same
`FaultRecord`), push the same `.takeException (some fault)` event, return the same
`.error (.User (.Error_ExceptionTaken ()))` with equal erased events, and preserve memory agreement
across any hardware AF/DBM update. -/
theorem memSingleRead_qty_fault_pair
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop} (pair : Bool)
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (huregs : UserContentRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)
    (A : DataLoadAcc acc) (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (D₁ : DataAbortReady s₁) (D₂ : DataAbortReady s₂)
    (size5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (qty : inQuantity16 va n)
    (faults : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) :
    ∃ (fault : FaultRecord) (t₁ t₂ : State) (es₁ es₂ : List Event) (alt₁ alt₂ : Alt),
      AArch64_MemSingle_read__1 va n acc true pair s₁ =
        .error (.User (.Error_ExceptionTaken ())) t₁ ∧
      AArch64_MemSingle_read__1 va n acc true pair s₂ =
        .error (.User (.Error_ExceptionTaken ())) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ (es₁ ++ [.takeException (some fault)]) ∧
      t₂.events.toList = s₂.events.toList ++ (es₂ ++ [.takeException (some fault)]) ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      alt₁ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      alt₂ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt₁.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt₂.update ∧
      (∀ pa, memOf s₁ pa = memOf s₂ pa → memOf t₁ pa = memOf t₂ pa) := by
  have sizeOk : ((n == 1) || ((n == 2) || ((n == 4) || ((n == 8) || (n == 16))))) = true := by
    rcases size5 with rfl | rfl | rfl | rfl | rfl <;> rfl
  have le16 : ((n : Int) ≤b 16) = true := by
    rcases size5 with rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨l₀, p₁, p₂, hl₁, hl₂, f₁, f₂, hpocc⟩ := occ_pair (site := 1631) hocc
  obtain ⟨initV, hv₁, hv₂⟩ := undefBvAt_pair l₀ (Sail.Int.toNatChecked ((n : Int) * 8))
    (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm))
  have J₁ := inScope_same_regs_mem I₁ f₁.1 f₁.2.1
  have J₂ := inScope_same_regs_mem I₂ f₂.1 f₂.2.1
  have hmem₁ : memOf p₁ = memOf s₁ := by unfold memOf; rw [f₁.2.1]
  have hmem₂ : memOf p₂ = memOf s₂ := by unfold memOf; rw [f₂.2.1]
  obtain ⟨ad₁, m₁, htr₁, alt₁, halt₁, evs₁, hag₁, walk₁, hacc₁, habi₁⟩ :=
    IsaWitness.Std.Exception.translateAddress_with_fault_shape J₁ true (n : Int)
  obtain ⟨ad₂, m₂, htr₂, alt₂, halt₂, evs₂, hag₂, walk₂, _, habi₂⟩ :=
    IsaWitness.Std.Exception.translateAddress_with_fault_shape J₂ true (n : Int)
  have hdb₁ : leafBase acc (translate c (memOf p₁) (accessOf acc true) va) p₁ = p₁ := by
    unfold leafBase; split
    · exact regsAt_data (by rcases A.data with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  have hdb₂ : leafBase acc (translate c (memOf p₂) (accessOf acc true) va) p₂ = p₂ := by
    unfold leafBase; split
    · exact regsAt_data (by rcases A.data with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [hdb₁] at walk₁
  rw [hdb₂] at walk₂
  have hreadsAgree : ∀ pa ∈ (eventDelta p₁ m₁).flatMap readBytes, memOf p₁ pa = memOf p₂ pa := by
    intro pa hpa
    rw [eventDelta_of_appends walk₁.2.2.1] at hpa
    obtain ⟨a, ha, i, hi, rfl⟩ := readBytes_mem_of_memAccesses hacc₁
      (fun x hx => translate_alt_update_addr_mem c (memOf p₁) (accessOf acc true) va halt₁ hx) hpa
    rw [hmem₁] at ha
    rw [hmem₁, hmem₂]
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hmem (a + i) (htab a ha i hi)]
  have hWL := walkLeak_of_releaseControls (fun s =>
      runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (fun _ h => h)
  obtain ⟨_, hFI₁⟩ := cfgAt_facts I₁.cfg
  obtain ⟨_, hFJ₁⟩ := cfgAt_facts J₁.cfg
  have hcreg : c.regime = .Regime_EL20 := by
    have h1 := hFI₁.regime
    rw [hreg] at h1; exact Option.some.inj h1.symm
  have hrelp₁ : runVal (TranslationRegime EL0) p₁ = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get p₁.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get p₁.regs) = 0#1 :=
    ⟨hcreg ▸ hFJ₁.regime, f₁.1 ▸ hmde, f₁.1 ▸ hhde⟩
  obtain ⟨hadEq, hevEq, _, _, _, hmemPres⟩ :=
    hWL p₁ p₂ va acc true (n : Int) ad₁ ad₂ m₁ m₂ hrelp₁ (f₁.1 ▸ htlb) (f₁.1 ▸ hrme) I₁.el0
      (f₁.1.symm ▸ f₂.1.symm ▸ huregs) (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hpocc
      htr₁ htr₂ hreadsAgree
  subst hadEq
  rw [eventDelta_of_appends walk₁.2.2.1, eventDelta_of_appends walk₂.2.2.1] at hevEq
  simp only [hmem₁] at halt₁
  have htrMemEq : translate c (memOf s₂) (accessOf acc true) va =
      translate c (memOf s₁) (accessOf acc true) va := by
    refine readSetLocal c (accessOf acc true) va (memOf s₁) (memOf s₂) fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hmem (a + i) (htab a ha i hi)]
  rw [hmem₂, htrMemEq] at halt₂
  obtain ⟨kind, level, hfk⟩ := faults alt₁ halt₁
  rw [hfk] at hag₁
  simp only [Agrees] at hag₁
  have hIsFault : IsFault ad₁ = true := by
    rw [IsFault, hag₁.2.1]
    cases kind <;> rfl
  obtain ⟨hshape₁, hdata₁⟩ := habi₁ hIsFault
  obtain ⟨hshape₂, hdata₂⟩ := habi₂ hIsFault
  have hm₁regs : m₁.regs = s₁.regs := walk₁.1.trans f₁.1
  have hm₂regs : m₂.regs = s₂.regs := walk₂.1.trans f₂.1
  obtain ⟨el₁, rec₁, entry₁, t₁, _, _, _, hent₁mem, _, hent₁ev, hctx₁, hq₁, htake₁, habort₁,
      _, hrcpt₁, _, _, _, _⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log s₁ m₁ va ad₁.fault
      D₁.phase D₁.lcfg D₁.noTme D₁.noNv2 D₁.notT16 hm₁regs hshape₁
      (by rw [hdata₁]; rcases A.data with h | h <;> rw [h] <;> rfl)
  obtain ⟨el₂, rec₂, entry₂, t₂, _, _, _, hent₂mem, _, hent₂ev, hctx₂, hq₂, htake₂, habort₂,
      _, hrcpt₂, _, _, _, _⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log s₂ m₂ va ad₁.fault
      D₂.phase D₂.lcfg D₂.noTme D₂.noNv2 D₂.notT16 hm₂regs hshape₂
      (by rw [hdata₂]; rcases A.data with h | h <;> rw [h] <;> rfl)
  have ht₁ev : t₁.events = entry₁.events :=
    IsaWitness.Std.Exception.takeException_events el₁ rec₁ m₁.regs._PC 0 entry₁ t₁ hctx₁ hq₁
      _ htake₁
  have ht₂ev : t₂.events = entry₂.events :=
    IsaWitness.Std.Exception.takeException_events el₂ rec₂ m₂.regs._PC 0 entry₂ t₂ hctx₂ hq₂
      _ htake₂
  have ht₁mem : t₁.mem = entry₁.mem := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := hrcpt₁; exact h
  have ht₂mem : t₂.mem = entry₂.mem := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := hrcpt₂; exact h
  have hrun_fault : ∀ (s p m t : State) (f : Frame s p) (M : MemPremises s)
      (hl : (occLabel 1631 : SailM ChoiceLabel) s = .ok l₀ p)
      (hv : undefined_bitvector_at l₀ (Sail.Int.toNatChecked ((n : Int) * 8)) p = .ok initV p)
      (htr : AArch64_TranslateAddress va acc true (n : Int) p = .ok ad₁ m)
      (hab : AArch64_Abort va ad₁.fault m = .error (.User (.Error_ExceptionTaken ())) t),
      AArch64_MemSingle_read__1 va n acc true pair s =
        .error (.User (.Error_ExceptionTaken ())) t := by
    intro s p m t f M hl hv htr hab
    unfold AArch64_MemSingle_read__1
    rw [bind_okS (show ArmFull.assert _ _ s = .ok () s by rw [sizeOk]; rfl)]
    rw [bind_okS (show (do let l ← occLabel 1631; Sail.BitVec.castWidth (m := n * 8) <$>
        undefined_bitvector_at l (Sail.Int.toNatChecked ((n : Int) * 8))) s =
        .ok (Sail.BitVec.castWidth initV) p by
      simp only [bind, EStateM.bind, hl, Functor.map, EStateM.map, hv])]
    rw [bind_okS (show HaveLSE2Ext () p = .ok true p by
      rw [HaveLSE2Ext, feature_run, f.1, M.lse2])]
    simp only [↓reduceIte]
    rw [bind_okS (show (do let v ← AllInAlignedQuantity va n 16; ArmFull.assert v _) p = .ok () p by
      unfold AllInAlignedQuantity
      simp only [bind_assoc]
      rw [bind_okS (show ArmFull.assert _ _ p = .ok () p by rw [le16]; rfl)]
      simp only [bind, EStateM.bind, pure, EStateM.pure]
      unfold inQuantity16 at qty
      rw [qty]; rfl)]
    rw [bind_okS (show (do let e ← HaveMTE2Ext (); pure (e && acc.tagchecked)) p = .ok false p by
      rw [bind_okS (show HaveMTE2Ext () p = .ok false p by
        rw [HaveMTE2Ext, feature_run, f.1, M.noMTE2])]; rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [bind_okS htr]
    simp only [hIsFault, ↓reduceIte, bind, EStateM.bind, hab]
  refine ⟨ad₁.fault, t₁, t₂, evs₁, evs₂, alt₁, alt₂,
    hrun_fault s₁ p₁ m₁ t₁ f₁ M₁ hl₁ hv₁ htr₁ habort₁,
    hrun_fault s₂ p₂ m₂ t₂ f₂ M₂ hl₂ hv₂ htr₂ habort₂,
    ?_, ?_, hevEq, halt₁, halt₂,
    ht₁mem.trans (hent₁mem.trans (walk₁.2.1.trans (by rw [f₁.2.1]))),
    ht₂mem.trans (hent₂mem.trans (walk₂.2.1.trans (by rw [f₂.2.1]))),
    fun pa hpa => by
      have hm : memOf m₁ pa = memOf m₂ pa := hmemPres pa (by rw [hmem₁, hmem₂]; exact hpa)
      unfold memOf at hm ⊢
      rw [ht₁mem, ht₂mem, hent₁mem, hent₂mem]; exact hm⟩
  · rw [ht₁ev, hent₁ev, Array.toList_push, walk₁.2.2.1, f₁.2.2.1, List.append_assoc]
  · rw [ht₂ev, hent₂ev, Array.toList_push, walk₂.2.2.1, f₂.2.2.1, List.append_assoc]

theorem memSingleRead_aligned_fault_pair
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop}
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (huregs : UserContentRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)
    (A : DataLoadAcc acc) (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (D₁ : DataAbortReady s₁) (D₂ : DataAbortReady s₂)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (haligned : isAligned va n = true)
    (faults : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) :
    ∃ (fault : FaultRecord) (t₁ t₂ : State) (es₁ es₂ : List Event) (alt₁ alt₂ : Alt),
      AArch64_MemSingle_read__1 va n acc true false s₁ =
        .error (.User (.Error_ExceptionTaken ())) t₁ ∧
      AArch64_MemSingle_read__1 va n acc true false s₂ =
        .error (.User (.Error_ExceptionTaken ())) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ (es₁ ++ [.takeException (some fault)]) ∧
      t₂.events.toList = s₂.events.toList ++ (es₂ ++ [.takeException (some fault)]) ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      alt₁ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      alt₂ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt₁.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt₂.update ∧
      (∀ pa, memOf s₁ pa = memOf s₂ pa → memOf t₁ pa = memOf t₂ pa) := by
  have size5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    rcases size with rfl | rfl | rfl | rfl <;> simp
  exact memSingleRead_qty_fault_pair false hreg hmde hhde htlb hrme huregs hcs hocc hmem htab
    I₁ I₂ A M₁ M₂ D₁ D₂ size5 (inQuantity16_of_aligned size5 haligned) faults

/-- Fault-branch two-run theorem for aligned EL0 GPR `Mem_read`. -/
theorem memRead_aligned_fault_pair
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop}
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (huregs : UserContentRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)
    (A : DataLoadAcc acc) (_gpr : acc.acctype = .AccessType_GPR)
    (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (D₁ : DataAbortReady s₁) (D₂ : DataAbortReady s₂)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (haligned : isAligned va n = true)
    (faults : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) :
    ∃ (fault : FaultRecord) (t₁ t₂ : State) (es₁ es₂ : List Event) (alt₁ alt₂ : Alt),
      Mem_read va n acc s₁ = .error (.User (.Error_ExceptionTaken ())) t₁ ∧
      Mem_read va n acc s₂ = .error (.User (.Error_ExceptionTaken ())) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ (es₁ ++ [.takeException (some fault)]) ∧
      t₂.events.toList = s₂.events.toList ++ (es₂ ++ [.takeException (some fault)]) ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      alt₁ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      alt₂ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt₁.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt₂.update ∧
      (∀ pa, memOf s₁ pa = memOf s₂ pa → memOf t₁ pa = memOf t₂ pa) := by
  have size5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    rcases size with rfl | rfl | rfl | rfl <;> simp
  have qty : inQuantity16 va n := inQuantity16_of_aligned size5 haligned
  have le16 : ((n : Int) ≤b 16) = true := by
    rcases size with rfl | rfl | rfl | rfl <;> rfl
  have not16 : (n == 16) = false := by
    rcases size with rfl | rfl | rfl | rfl <;> rfl
  have al : IsAligned__1 va (n : Int) = true :=
    isAligned1_of va n (by omega) (by unfold isAligned at haligned; simpa using haligned)
  obtain ⟨l₁, u₁, u₂, hl₁, hl₂, fa₁, fa₂, huocc⟩ := occ_pair (site := 1640) hocc
  obtain ⟨_, hv₁, hv₂⟩ := undefConstraint_pair l₁
    (fa₁.2.2.2.1.trans (hcs.trans fa₂.2.2.2.1.symm))
  obtain ⟨l₂, q₁, q₂, hw₁, hw₂, fb₁, fb₂, hqocc⟩ := occ_pair (site := 1641) huocc
  obtain ⟨_, hq₁, hq₂⟩ := undefBvAt_pair l₂ (Sail.Int.toNatChecked ((n : Int) * 8))
    (fb₁.2.2.2.1.trans (fa₁.2.2.2.1.trans (hcs.trans (fa₂.2.2.2.1.symm.trans fb₂.2.2.2.1.symm))))
  have f₁ : Frame s₁ q₁ := fa₁.trans fb₁
  have f₂ : Frame s₂ q₂ := fa₂.trans fb₂
  have hmem₁ : memOf q₁ = memOf s₁ := by unfold memOf; rw [f₁.2.1]
  have M₁' : MemPremises q₁ :=
    ⟨f₁.1 ▸ M₁.lse2, f₁.1 ▸ M₁.noMTE2,
      (runVal_regs (alignmentEnforced_det s₁ I₁.execEL0) f₁.1).trans M₁.noAlignCheck⟩
  have M₂' : MemPremises q₂ :=
    ⟨f₂.1 ▸ M₂.lse2, f₂.1 ▸ M₂.noMTE2,
      (runVal_regs (alignmentEnforced_det s₂ I₂.execEL0) f₂.1).trans M₂.noAlignCheck⟩
  have hreg₁ : runVal (TranslationRegime EL0) q₁ = some .Regime_EL20 := by
    obtain ⟨_, hFI₁⟩ := cfgAt_facts I₁.cfg
    obtain ⟨_, hFQ₁⟩ := cfgAt_facts (inScope_same_regs_mem I₁ f₁.1 f₁.2.1).cfg
    have hcreg : c.regime = .Regime_EL20 := by
      have h1 := hFI₁.regime; rw [hreg] at h1; exact Option.some.inj h1.symm
    exact hcreg ▸ hFQ₁.regime
  obtain ⟨fault, t₁, t₂, es₁, es₂, alt₁, alt₂, hs₁, hs₂, hev₁, hev₂, heveq, halt₁, halt₂,
      htm₁, htm₂, hmp⟩ :=
    memSingleRead_aligned_fault_pair hreg₁ (f₁.1 ▸ hmde) (f₁.1 ▸ hhde)
      (f₁.1 ▸ htlb) (f₁.1 ▸ hrme) (f₁.1.symm ▸ f₂.1.symm ▸ huregs)
      (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hqocc
      (fun pa hp => by rw [f₁.2.1, f₂.2.1]; exact hmem pa hp)
      (by rw [hmem₁]; exact htab)
      (inScope_same_regs_mem I₁ f₁.1 f₁.2.1) (inScope_same_regs_mem I₂ f₂.1 f₂.2.1)
      A M₁' M₂' (dataAbortReady_of_regs_eq f₁.1 D₁) (dataAbortReady_of_regs_eq f₂.1 D₂)
      size haligned (by rw [hmem₁]; exact faults)
  have hmr2_err : ∀ (s u q t : State) (cVal : Constraint)
      (bVal : BitVec (Sail.Int.toNatChecked ((n : Int) * 8)))
      (f : Frame s q) (M : MemPremises s)
      (hl : (occLabel 1640 : SailM ChoiceLabel) s = .ok l₁ u)
      (hv : undefined_Constraint l₁ () u = .ok cVal u)
      (hw : (occLabel 1641 : SailM ChoiceLabel) u = .ok l₂ q)
      (hq : undefined_bitvector_at l₂ (Sail.Int.toNatChecked ((n : Int) * 8)) q = .ok bVal q)
      (hs : AArch64_MemSingle_read__1 va n acc true false q =
        .error (.User (.Error_ExceptionTaken ())) t),
      Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t := by
    intro s u q t cVal bVal f M hl hv hw hq hs
    have h2 : Mem_read__2 va n acc false false s =
        .error (.User (.Error_ExceptionTaken ())) t := by
      unfold Mem_read__2
      dsimp only
      rw [bind_okS (show (do let l ← occLabel 1640; undefined_Constraint l ()) s = .ok cVal u by
        simp only [bind, EStateM.bind, hl, hv])]
      rw [bind_okS (show (do let l ← occLabel 1641; Sail.BitVec.castWidth (m := n * 8) <$>
          undefined_bitvector_at l (Sail.Int.toNatChecked ((n : Int) * 8))) u =
          .ok (Sail.BitVec.castWidth bVal) q by
        simp only [bind, EStateM.bind, hw, Functor.map, EStateM.map, hq])]
      simp only [Bool.false_eq_true, ↓reduceIte, al, Bool.not_true, Bool.false_and, Bool.and_false,
        not16, pure_bind]
      have hlse : (HaveLSE2Ext () >>= fun b =>
          if b then AllInAlignedQuantity va (↑n) 16 else pure false) q = .ok true q := by
        rw [bind_okS (show HaveLSE2Ext () q = .ok true q by
          rw [HaveLSE2Ext, feature_run, f.1, M.lse2])]
        simp only [↓reduceIte]
        unfold AllInAlignedQuantity
        rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16)
          "sail-inputs/03-v8_base.sail:22745.28-22745.29" q = .ok () q by rw [le16]; rfl)]
        unfold inQuantity16 at qty
        exact congrArg (fun b => EStateM.Result.ok b q) qty
      have hsingle : ((HaveLSE2Ext () >>= fun b =>
            if b then AllInAlignedQuantity va (↑n) 16 else pure false) >>= fun w =>
          if w then Sail.BitVec.castWidth (m := n * 8) <$>
            AArch64_MemSingle_read__1 va n acc true false
          else Sail.BitVec.castWidth (m := n * 8) <$>
            AArch64_MemSingle_read__1 va n acc true false) q =
          .error (.User (.Error_ExceptionTaken ())) t := by
        rw [bind_okS hlse]; simp only [↓reduceIte, Functor.map, EStateM.map, hs]
      simp only [bind, EStateM.bind, pure, EStateM.pure] at hlse ⊢
      rw [hlse]; simp only [↓reduceIte, Functor.map, EStateM.map, hs]
    unfold Mem_read
    rw [bind_okS (show ArmFull.assert _ _ s = .ok () s by
      rcases size with rfl | rfl | rfl | rfl <;> rfl)]
    simp only [Functor.map, EStateM.map, h2]
  refine ⟨fault, t₁, t₂, es₁, es₂, alt₁, alt₂,
    hmr2_err s₁ u₁ q₁ t₁ _ _ f₁ M₁ hl₁ hv₁ hw₁ hq₁ hs₁,
    hmr2_err s₂ u₂ q₂ t₂ _ _ f₂ M₂ hl₂ hv₂ hw₂ hq₂ hs₂,
    ?_, ?_, heveq, by rw [← hmem₁]; exact halt₁, by rw [← hmem₁]; exact halt₂,
    htm₁.trans (by rw [f₁.2.1]), htm₂.trans (by rw [f₂.2.1]),
    fun pa hpa => hmp pa (by unfold memOf; rw [f₁.2.1, f₂.2.1]; exact hpa)⟩
  · rw [hev₁, f₁.2.2.1]
  · rw [hev₂, f₂.2.2.1]

/-- Unified two-run theorem for aligned EL0 GPR `Mem_read` covering **both** the normal-return
branch (backed non-MMIO RAM) and the translation-fault branch (`AArch64_Abort` ->
`.error (.User (.Error_ExceptionTaken ()))` with equal `FaultRecord` and equal erased events). -/
theorem memRead_aligned_pair_both
    {s₁ s₂ : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop}
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (huregs : UserContentRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ pa, pubMem pa → s₁.mem.get? pa = s₂.mem.get? pa)
    (htab : ∀ a ∈ (translate c (memOf s₁) (accessOf acc true) va).reads, ∀ i < 8, pubMem (a + i))
    (I₁ : InScope s₁ va acc c) (I₂ : InScope s₂ va acc c)
    (A : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (M₁ : MemPremises s₁) (M₂ : MemPremises s₂)
    (D₁ : DataAbortReady s₁) (D₂ : DataAbortReady s₂)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (haligned : isAligned va n = true)
    (backedOk : ∀ alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s₁.mem alt.update).get? (pa + i)).isSome) ∧
        (∀ i < n, ((applyUpdate c.ee s₂.mem alt.update).get? (pa + i)).isSome)) :
    (∃ v₁ t₁ v₂ t₂ es₁ es₂ alt,
      Mem_read va n acc s₁ = .ok v₁ t₁ ∧
      Mem_read va n acc s₂ = .ok v₂ t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = s₁.regs ∧ t₂.regs = s₂.regs ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      alt ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt.update) ∨
    (∃ (fault : FaultRecord) (t₁ t₂ : State) (es₁ es₂ : List Event) (alt₁ alt₂ : Alt),
      Mem_read va n acc s₁ = .error (.User (.Error_ExceptionTaken ())) t₁ ∧
      Mem_read va n acc s₂ = .error (.User (.Error_ExceptionTaken ())) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ (es₁ ++ [.takeException (some fault)]) ∧
      t₂.events.toList = s₂.events.toList ++ (es₂ ++ [.takeException (some fault)]) ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      alt₁ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      alt₂ ∈ (translate c (memOf s₁) (accessOf acc true) va).alts ∧
      t₁.mem = applyUpdate c.ee s₁.mem alt₁.update ∧
      t₂.mem = applyUpdate c.ee s₂.mem alt₂.update ∧
      (∀ pa, memOf s₁ pa = memOf s₂ pa → memOf t₁ pa = memOf t₂ pa)) := by
  have nf : (accessOf acc true).fetch = false := by
    unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s₁) (accessOf acc true) va nf with
    ⟨alt₀, pa, attrs, ng, gp, hsing, hok⟩ | hfaults
  · left
    refine memRead_aligned_pair hreg hmde hhde htlb hrme huregs hcs hocc hmem htab I₁ I₂
      A gpr M₁ M₂ size haligned ?_
    intro alt halt
    rw [hsing, List.mem_singleton] at halt
    subst halt
    obtain ⟨h1, h2, h3, h4⟩ := backedOk alt (by rw [hsing]; exact List.mem_singleton_self _)
      pa attrs ng gp hok
    exact ⟨pa, attrs, ng, gp, hok, h1, h2, h3, h4⟩
  · right
    exact memRead_aligned_fault_pair hreg hmde hhde htlb hrme huregs hcs hocc hmem htab I₁ I₂
      A gpr M₁ M₂ D₁ D₂ size haligned hfaults

/-! ## `UserContentRegsEq` helpers (exported so `Release` needs no `ArmFull.Regs` internals) -/

private theorem withUserBits_idem_mr (a b c : BitVec 64) :
    withUserBits (withUserBits a b) c = withUserBits a c := by
  unfold withUserBits
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;>
    cases userPstateMask.getLsbD i <;> rfl

theorem userContentOf_idem (r₀ r₁ r₂ : Regs) :
    userContentOf (userContentOf r₀ r₁) r₂ = userContentOf r₀ r₂ := by
  unfold userContentOf
  simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
    Regs.ref_BitVec_64_get, Regs.ref_BitVec_64_set]
  congr 1
  funext k
  by_cases h1 : k = .SPSR_EL2
  · subst h1; simp [withUserBits_idem_mr]
  · by_cases h2 : k = .SPSR_EL1
    · subst h2; simp [withUserBits_idem_mr]
    · by_cases h3 : k = .TPIDR2_EL0
      · subst h3; simp
      · by_cases h4 : k = .TPIDR_EL0
        · subst h4; simp
        · simp [h1, h2, h3, h4]

theorem userContentRegsEq_set_gpr {r₀ r : Regs} (h : UserContentRegsEq r₀ r)
    (i : Nat) (v : BitVec 64) :
    UserContentRegsEq r₀ { r with gpr := r.gpr.setIfInBounds i v } := by
  unfold UserContentRegsEq at *
  have hg : { userContentOf r₀ r with gpr := r.gpr.setIfInBounds i v } =
      userContentOf r₀ { r with gpr := r.gpr.setIfInBounds i v } := by
    unfold userContentOf
    simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
      Regs.ref_BitVec_64_get, Regs.ref_BitVec_64_set]
  rw [← hg, ← h]

theorem userContentOf_set_see (r₀ r : Regs) (v : Int) :
    userContentOf (Register.SEE.set v r₀) (Register.SEE.set v r) =
      Register.SEE.set v (userContentOf r₀ r) := by
  unfold userContentOf
  simp only [Register.SEE, Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1,
    Register.SPSR_EL2, Regs.ref_Int_set, Regs.ref_BitVec_64_get, Regs.ref_BitVec_64_set]

theorem userContentRegsEq_of_sysBaseline_pair {r₀ r₁ r₂ : Regs}
    (h1 : UserContentRegsEq (Register.SEE.set (Register.SEE.get r₁) r₀) r₁)
    (h2 : UserContentRegsEq (Register.SEE.set (Register.SEE.get r₂) r₀) r₂)
    (hsee : Register.SEE.get r₁ = Register.SEE.get r₂) :
    UserContentRegsEq r₁ r₂ := by
  unfold UserContentRegsEq at *
  calc r₂ = userContentOf (Register.SEE.set (Register.SEE.get r₂) r₀) r₂ := h2
    _ = userContentOf (userContentOf (Register.SEE.set (Register.SEE.get r₁) r₀) r₁) r₂ := by
          rw [← hsee, userContentOf_idem]
    _ = userContentOf r₁ r₂ := by rw [← h1]

end IsaWitness.ModelIface.Step.TwoRun
