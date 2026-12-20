/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemHooks

@[expose] public noncomputable section
/-!
# D2771: Fetch-time `NoGICFetch` hook for `AArch64_MemSingle_read` (`IFETCH`)

States `NoGICFetch s va` over `translate.alts` (covering both Normal+X and Device+X pages, since
`el0FetchPA?` uses `okResult` which returns `none` when `instrDev = true`), proves the 3-line
bridge `noGICFetch_of_el0FetchPA`, and discharges `OrigS OEL0S` for aligned 4-byte `IFETCH`
(`AArch64_MemSingle_read`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-- An EL0 instruction fetch at `va` from start-state `s` cannot translate to a `GIC_BASE`
physical address. Covers both Normal+X and Device+X pages. -/
def NoGICFetch (s : State) (va : BitVec 64) : Prop :=
  ∀ c, cfgAt s va = some c →
    ∀ alt ∈ (translate c (memOf s)
      { fetch := true, read := false, write := false, aligned := true } va).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
        pa >>> 16 ≠ GIC_BASE.toNat

/-- Bridge from `el0FetchPA?` (Normal+X resident code page): `el0FetchPA? s va = some pa` means
`translate.alts` is a singleton `[okAlt]`, so `pa >>> 16 ≠ GIC_BASE.toNat` gives `NoGICFetch`. -/
theorem noGICFetch_of_el0FetchPA {s : State} {va : BitVec 64} {pa : Nat}
    (hf : el0FetchPA? s va = some pa) (hne : pa >>> 16 ≠ GIC_BASE.toNat) :
    NoGICFetch s va := by
  intro c hc alt halt pa' attrs nG gp hout
  unfold el0FetchPA? at hf
  rw [hc] at hf
  dsimp only [Bind.bind, Option.bind] at hf
  cases hok : okResult (translate c (memOf s)
      { fetch := true, read := false, write := false, aligned := true } va) with
  | none => rw [hok] at hf; cases hf
  | some p =>
    rw [hok] at hf; dsimp only [Pure.pure] at hf; cases hf
    unfold okResult at hok
    cases halts : (translate c (memOf s)
        { fetch := true, read := false, write := false, aligned := true } va).alts with
    | nil => rw [halts] at hok; simp at hok
    | cons a rest =>
      cases rest with
      | cons _ _ => rw [halts] at hok; simp at hok
      | nil =>
        rw [halts] at hok halt
        rcases List.mem_singleton.mp halt with rfl
        rcases alt with ⟨out, upd⟩
        cases out with
        | fault _ _ => simp at hok
        | ok pa0 _ _ _ =>
          simp at hok hout
          rcases hok with ⟨rfl, _⟩
          rcases hout with ⟨rfl, _, _, _⟩
          exact hne

private theorem field_eq_of_testBit {a b hi lo : Nat}
    (h : ∀ k, lo ≤ k → k ≤ hi → a.testBit k = b.testBit k) : field a hi lo = field b hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hi' : i < hi + 1 - lo
  · simp only [hi', decide_true, Bool.true_and]
    exact h (lo + i) (by omega) (by omega)
  · simp [hi']

private theorem granuleBits_ge_12 (g : TGx) : 12 ≤ granuleBits g := by
  cases g <;> decide

private theorem nextTable_of_flagsOnly {c : Cfg} {d d' : BitVec 64} (hf : FlagsOnly d d') :
    c.nextTable d'.toNat = c.nextTable d.toNat := by
  unfold Cfg.nextTable
  have hg : 12 ≤ granuleBits c.tgx := granuleBits_ge_12 c.tgx
  have h1 : field d'.toNat 47 (granuleBits c.tgx) = field d.toNat 47 (granuleBits c.tgx) :=
    field_eq_of_testBit fun k hlo _ => hf k (by omega) (by omega)
  have h2 : field d'.toNat 15 12 = field d.toNat 15 12 :=
    field_eq_of_testBit fun k hlo _ => hf k (by omega) (by omega)
  simp only [h1, h2]

private theorem leafBase_of_flagsOnly {c : Cfg} {level : Nat} {d d' : BitVec 64}
    (hf : FlagsOnly d d') : c.leafBase level d'.toNat = c.leafBase level d.toNat := by
  unfold Cfg.leafBase
  have hg : 12 ≤ granuleBits c.tgx := granuleBits_ge_12 c.tgx
  have h1 : field d'.toNat 47 (granuleBits c.tgx + stride c.tgx * (3 - level)) =
      field d.toNat 47 (granuleBits c.tgx + stride c.tgx * (3 - level)) :=
    field_eq_of_testBit fun k hlo _ => hf k (by omega) (by omega)
  have h2 : field d'.toNat 15 12 = field d.toNat 15 12 :=
    field_eq_of_testBit fun k hlo _ => hf k (by omega) (by omega)
  simp only [h1, h2]

private theorem tablePerms_add_of_flagsOnly {t : TablePerms} {d d' : BitVec 64}
    (hf : FlagsOnly d d') : t.add d'.toNat = t.add d.toNat := by
  unfold TablePerms.add
  have h62 : field d'.toNat 62 61 = field d.toNat 62 61 :=
    field_eq_of_testBit fun k hlo _ => hf k (by omega) (by omega)
  rw [h62, hf 60 (by omega) (by omega), hf 59 (by omega) (by omega)]

private theorem contiguous_of_flagsOnly {c : Cfg} {level : Nat} {d d' : BitVec 64}
    (hf : FlagsOnly d d') : c.contiguous level d'.toNat = c.contiguous level d.toNat := by
  unfold Cfg.contiguous
  rw [hf 52 (by omega) (by omega)]

private theorem outputAddr_of_flagsOnly {c : Cfg} {level : Nat} {d d' : BitVec 64}
    {va : BitVec 64} (hf : FlagsOnly d d') :
    c.outputAddr level (c.leafBase level d'.toNat) d'.toNat va =
      c.outputAddr level (c.leafBase level d.toNat) d.toNat va := by
  unfold Cfg.outputAddr
  rw [leafBase_of_flagsOnly hf, contiguous_of_flagsOnly hf]


private theorem field_eq_of_flagsOnly {d1 d2 : BitVec 64} (hf : FlagsOnly d1 d2)
    (hi lo : Nat) (h7 : hi < 7 ∨ 7 < lo) (h10 : hi < 10 ∨ 10 < lo) :
    field d2.toNat hi lo = field d1.toNat hi lo :=
  field_eq_of_testBit fun k hlo hhi => hf k (by omega) (by omega)

private theorem attrs_of_flagsOnly {c : Cfg} {acc : Access} {d1 d2 : BitVec 64}
    (hf : FlagsOnly d1 d2) :
    c.attrs acc d2.toNat = c.attrs acc d1.toNat := by
  unfold Cfg.attrs
  rw [field_eq_of_flagsOnly hf 4 2 (Or.inl (by omega)) (Or.inl (by omega)),
      field_eq_of_flagsOnly hf 9 8 (Or.inr (by omega)) (Or.inl (by omega))]

private def WalkRelF (c : Cfg)
    (w1 w2 : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)) : Prop :=
  w2.1 = w1.1 ∧
  match w1.2, w2.2 with
  | .error e1, .error e2 => e1 = e2
  | .ok (lv1, a1, d1, t1), .ok (lv2, a2, d2, t2) =>
      lv1 = lv2 ∧ a1 = a2 ∧ t1 = t2 ∧ IsaWitness.Std.Cycle.DescStep c d1 d2
  | _, _ => False

private theorem walkRelF_err {c : Cfg} {rs : List Nat} {e : FaultKind × Nat} :
    WalkRelF c (rs, .error e) (rs, .error e) := ⟨rfl, rfl⟩

private theorem walkRelF_cons {c : Cfg} {a : Nat}
    {w1 w2 : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)}
    (h : WalkRelF c w1 w2) : WalkRelF c (a :: w1.1, w1.2) (a :: w2.1, w2.2) :=
  ⟨congrArg (a :: ·) h.1, h.2⟩

private theorem walkFrom_descStepF (c : Cfg) (m m' : PhysMem) (va : BitVec 64) :
    ∀ fuel level base t,
      (∀ a ∈ (c.walkFrom m va fuel level base t).1,
        IsaWitness.Std.Cycle.DescStep c (readDesc m c.ee a) (readDesc m' c.ee a)) →
      WalkRelF c (c.walkFrom m va fuel level base t) (c.walkFrom m' va fuel level base t)
  | 0, _, _, _, _ => walkRelF_err
  | fuel + 1, level, base, t, hstep => by
    unfold Cfg.walkFrom at hstep ⊢
    dsimp only at hstep ⊢
    by_cases hoa : c.oaOutOfRange (c.descAddr level base va) = true
    · simp only [hoa, ite_true]; exact walkRelF_err
    · simp only [hoa] at hstep ⊢
      have hcur : IsaWitness.Std.Cycle.DescStep c
          (readDesc m c.ee (c.descAddr level base va))
          (readDesc m' c.ee (c.descAddr level base va)) :=
        hstep _ (List.mem_cons_self ..)
      generalize hd1 : readDesc m c.ee (c.descAddr level base va) = d1 at hcur hstep ⊢
      generalize hd2 : readDesc m' c.ee (c.descAddr level base va) = d2 at hcur ⊢
      have hf := hcur.1
      have h0 : d2.toNat.testBit 0 = d1.toNat.testBit 0 := hf 0 (by omega) (by omega)
      have h1 : d2.toNat.testBit 1 = d1.toNat.testBit 1 := hf 1 (by omega) (by omega)
      by_cases hb0 : (!d1.toNat.testBit 0) = true
      · simp only [h0, hb0, ite_true]; exact walkRelF_err
      · simp only [h0, hb0] at hstep ⊢
        by_cases htbl : (d1.toNat.testBit 1 && (level != 3)) = true
        · simp only [h1, htbl, ite_true] at hstep ⊢
          rw [nextTable_of_flagsOnly hf, tablePerms_add_of_flagsOnly hf]
          have hsub : ∀ a ∈ (c.walkFrom m va fuel (level + 1) (c.nextTable d1.toNat)
              (if c.hpd then t else t.add d1.toNat)).1,
              IsaWitness.Std.Cycle.DescStep c (readDesc m c.ee a) (readDesc m' c.ee a) :=
            fun a ha => hstep a (List.mem_cons_of_mem _ ha)
          exact walkRelF_cons (walkFrom_descStepF c m m' va fuel (level + 1)
            (c.nextTable d1.toNat) (if c.hpd then t else t.add d1.toNat) hsub)
        · simp only [h1, htbl]
          by_cases hblk : (d1.toNat.testBit 1 || c.blockOK level) = true
          · simp only [hblk, ite_true]
            rw [contiguous_of_flagsOnly hf, outputAddr_of_flagsOnly hf,
              hf 16 (by omega) (by omega)]
            have haf : (!d2.toNat.testBit 10 && !c.ha) = (!d1.toNat.testBit 10 && !c.ha) := by
              cases hha : c.ha
              · rw [hcur.2.2.1 hha]
              · simp
            rw [haf]
            by_cases hc1 : (c.contiguous level d1.toNat &&
                (granuleBits c.tgx + stride c.tgx * (3 - level) +
                  contiguousLog c.tgx level > c.iaBits) && c.contigFault) = true
            · simp only [hc1, ite_true]; exact walkRelF_err
            · simp only [hc1]
              by_cases hc2 : ((level < 3) && d1.toNat.testBit 16 && c.nTFault) = true
              · simp only [hc2, ite_true]; exact walkRelF_err
              · simp only [hc2]
                by_cases hc3 : c.oaOutOfRange (c.outputAddr level (c.leafBase level d1.toNat)
                    d1.toNat va) = true
                · simp only [hc3, ite_true]; exact walkRelF_err
                · simp only [hc3]
                  by_cases hc4 : (!d1.toNat.testBit 10 && !c.ha) = true
                  · simp only [hc4, ite_true]; exact walkRelF_err
                  · simp only [hc4]; exact ⟨rfl, rfl, rfl, rfl, hcur⟩
          · simp only [hblk]; exact walkRelF_err

/-- Transport an `.ok pa` fetch alternative from `{s with mem := m_ref}` back to `s` under
`TakenMem s m_ref`. -/
theorem fetch_ok_before {s : State} {m_ref : Mem} (inv : TakenMem s m_ref)
    {va : BitVec 64} {c : Cfg} (hc : cfgAt s va = some c)
    {alt : Alt}
    (halt : alt ∈ (translate c (memOf { s with mem := m_ref })
      { fetch := true, read := false, write := false, aligned := true } va).alts)
    {pa : Nat} {attrs : Attrs} {nG gp : Bool} (hok : alt.outcome = .ok pa attrs nG gp) :
    ∃ alt0 ∈ (translate c (memOf s)
      { fetch := true, read := false, write := false, aligned := true } va).alts,
      ∃ attrs0 nG0 gp0, alt0.outcome = .ok pa attrs0 nG0 gp0 := by
  let acc : Access := { fetch := true, read := false, write := false, aligned := true }
  change alt ∈ (translate c (memOf { s with mem := m_ref }) acc va).alts at halt
  change ∃ alt0 ∈ (translate c (memOf s) acc va).alts, _
  have hds := inv.2.2.1 va c acc hc
  unfold translate at hds halt ⊢
  by_cases hcond : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · simp only [hcond, ite_true] at halt
    rcases List.mem_singleton.mp halt with rfl
    cases hok
  · simp only [hcond, Bool.false_eq_true, ite_false] at hds halt ⊢
    have hstep : ∀ addr ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1,
        DescStep c (readDesc (memOf s) c.ee addr)
          (readDesc (memOf { s with mem := m_ref }) c.ee addr) := by
      intro addr ha
      apply hds addr
      generalize hw1 : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = w1 at ha ⊢
      rcases w1 with ⟨r1, res1⟩
      cases res1 <;> exact ha
    have hwalk := (walkFrom_descStepF c (memOf s) (memOf { s with mem := m_ref })
      va 4 c.startLevel c.tableBase0 {} hstep).2
    generalize hw1 : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = w1 at hwalk ⊢
    generalize hw2 : c.walkFrom (memOf { s with mem := m_ref }) va 4 c.startLevel c.tableBase0 {} = w2 at hwalk halt
    rcases w1 with ⟨r1, res1⟩
    rcases w2 with ⟨r2, res2⟩
    cases res1 with
    | error e1 =>
      cases res2 with
      | ok _ => exact hwalk.elim
      | error e2 =>
        dsimp only at halt
        rcases List.mem_singleton.mp halt with rfl
        cases hok
    | ok leaf1 =>
      rcases leaf1 with ⟨lv1, a1, d1, tp1⟩
      cases res2 with
      | error _ => exact hwalk.elim
      | ok leaf2 =>
        rcases leaf2 with ⟨lv2, a2, d2, tp2⟩
        obtain ⟨rfl, rfl, rfl, hdesc⟩ := hwalk
        have hp_eq : c.el0Perms tp1 d2.toNat = c.el0Perms tp1 d1.toNat :=
          el0Perms_of_descStep tp1 hdesc
        have hat_eq : c.attrs acc d2.toNat = c.attrs acc d1.toNat :=
          attrs_of_flagsOnly hdesc.1
        have hoa_eq : c.outputAddr lv1 (c.leafBase lv1 d2.toNat) d2.toNat va =
            c.outputAddr lv1 (c.leafBase lv1 d1.toNat) d1.toNat va :=
          outputAddr_of_flagsOnly hdesc.1
        have hfl_eq : ∀ k : FaultKind, ∀ alt' ∈
            (if c.ha && !d2.toNat.testBit 10 then [false, true] else [false]).flatMap (fun af =>
              (if k == .alignment && (c.dbmWritable d2.toNat && acc.write) then [false, true] else [false]).map fun db =>
                Alt.mk (.fault k lv1) (leafUpdate a1 d2 af db)),
            alt'.outcome ≠ .ok pa attrs nG gp := by
          intro k alt' hmem
          simp only [List.mem_flatMap, List.mem_map] at hmem
          rcases hmem with ⟨af, _, db, _, rfl⟩
          intro h; cases h
        dsimp only at halt ⊢
        rw [hp_eq, hat_eq] at halt
        by_cases halign : (!acc.fetch && (c.attrs acc d1.toNat).device && !acc.aligned) = true
        · rw [ite_eq_left halign] at halt
          exact absurd hok (hfl_eq .alignment alt halt)
        · rw [ite_eq_right halign] at halt ⊢
          by_cases hindev : (acc.fetch && (c.attrs acc d1.toNat).device && (c.el0Perms tp1 d1.toNat).x) = true
          · rw [ite_eq_left hindev] at halt ⊢
            rcases List.mem_append.mp halt with hf | hokm
            · exact absurd hok (hfl_eq .permission alt hf)
            · rcases List.mem_singleton.mp hokm with rfl
              rw [hoa_eq] at hok
              cases hok
              exact ⟨_, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), _, _, _, rfl⟩
          · rw [ite_eq_right hindev] at halt ⊢
            by_cases hpf : (if acc.fetch = true then !(c.el0Perms tp1 d1.toNat).x
                else acc.read && !(c.el0Perms tp1 d1.toNat).r || acc.write && !(c.el0Perms tp1 d1.toNat).w) = true
            · rw [ite_eq_left hpf] at halt
              exact absurd hok (hfl_eq .permission alt halt)
            · rw [ite_eq_right hpf] at halt ⊢
              rcases List.mem_singleton.mp halt with rfl
              rw [hoa_eq] at hok
              cases hok
              exact ⟨_, List.mem_singleton.mpr rfl, _, _, _, rfl⟩

/-- `sail_mem_read` with `.AK_ifetch ()` is non-classified and preserves `OEL0`. -/
theorem orig_memRead_ifetch_noGIC {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (hak : req.access_kind = .AK_ifetch ()) :
    Orig OEL0 OEL0 (PreSail.sail_mem_read req : M _) := by
  refine ⟨mr_memRead req, fun s m u hu _ => ?_⟩
  let ev : Sail.ConcurrencyInterfaceV1.Event :=
    .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  have hnev : newEvents u ((PreSail.sail_mem_read req : M _) u) = [ev] := by
    obtain ⟨d, e, _⟩ := mr_memRead req u
    rw [newEvents_of e]
    let x1 : St := {u with events := u.events.push ev}
    have unf : (PreSail.sail_mem_read req : M _) u =
        ((PreSail.logEvent ev : M Unit) >>= fun _ =>
          (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
            fun v => pure (.Ok v)) u := rfl
    rw [unf, bind_ok (rfl : (PreSail.logEvent ev : M Unit) u = .ok () x1)] at e
    rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat x1 with
      ⟨v, hv⟩ | ⟨er, herr⟩
    · rw [bind_ok hv] at e; have : x1.events.toList = u.events.toList ++ d := e; simpa [x1] using this.symm
    · rw [bind_err herr] at e; have : x1.events.toList = u.events.toList ++ d := e; simpa [x1] using this.symm
  have hregs : (finSt ((PreSail.sail_mem_read req : M _) u)).regs = u.regs := by
    let x1 : St := {u with events := u.events.push ev}
    have unf : (PreSail.sail_mem_read req : M _) u =
        ((PreSail.logEvent ev : M Unit) >>= fun _ =>
          (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
            fun v => pure (.Ok v)) u := rfl
    rw [unf, bind_ok (rfl : (PreSail.logEvent ev : M Unit) u = .ok () x1)]
    rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat x1 with
      ⟨v, hv⟩ | ⟨er, herr⟩
    · rw [bind_ok hv]; rfl
    · rw [bind_err herr]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hnev]
    refine ⟨?_, ?_⟩
    · intro e hev a ht
      rcases List.mem_singleton.mp hev with rfl
      simp [ev, hak, Touches, armCls] at ht
    · intro e hev
      rcases List.mem_singleton.mp hev with rfl
      simp [ev]
  · intro a t ht
    have htr : t.regs = u.regs := by rw [← hregs, ht]; rfl
    rw [hnev]
    simp only [replayWrites, List.foldl, applyEvent]
    exact ⟨hu.1, hu.2.1, originRegsEq_of_regs htr hu.2.2.1, hu.2.2.2⟩
  · intro hidle
    rw [hregs]; exact hidle

/-- `PhysMemRead` for `IFETCH` when `desc.paddress.address` is not in `GIC_BASE` (or `size < 4`). -/
theorem orig_physMemRead_ifetch_noGIC (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hs : State)
    (hifetch : accdesc.acctype = .AccessType_IFETCH)
    (hnoGIC : size ≥ 4 → desc.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat) :
    Orig (OEL0At hs) (OEL0At hs) (PhysMemRead desc size accdesc ti) := by
  have hmr : MemReify (PhysMemRead desc size accdesc ti) :=
    (SSDirect.ArmFull.Functions.PhysMemRead desc size accdesc ti).1
  unfold PhysMemRead at hmr ⊢
  dsimp only at hmr ⊢
  split
  · rename_i hgic
    have hge : 4 ≤ size := by
      have h1 := ((Bool.and_eq_true _ _).mp hgic).1
      change decide (size ≥ 4) = true at h1
      exact of_decide_eq_true h1
    have hsh : desc.paddress.address.toNat >>> 16 = GIC_BASE.toNat :=
      pa_shift16_of_gic_eq desc.paddress.address ((Bool.and_eq_true _ _).mp hgic).2
    exact absurd hsh (hnoGIC hge)
  · split
    · exact orig_pure _ (ors_at hs)
    · have hak : AccessDescriptor_to_Access_kind accdesc = .AK_ifetch () := by
        unfold AccessDescriptor_to_Access_kind
        rw [hifetch]
      exact orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (orig_memRead_ifetch_noGIC _ hak))
        (fun _ => orig_pure _ (ors_at hs))

/-- `AArch64_TranslateAddress` bind for aligned `IFETCH`, transporting `NoGICFetch s va` into
`ad.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat`. -/
theorem orig_translateAddress_bind_ifetch (hTE : SupplyTranslateEquiv)
    (va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hacc : AccInScopeV2 acc)
    (hif : acc.acctype = .AccessType_IFETCH) (hr : acc.read = false) (hw : acc.write = false)
    {B : OPred} {β : Type} (k : AddressDescriptor → M β)
    (hmr : ∀ ad, MemReify (k ad))
    (hk : ∀ (hs : State) (ad : AddressDescriptor),
      (IsFault ad = false →
        ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
        ad.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat) →
      Orig (OEL0At hs) B (k ad)) :
    Orig (fun s m u => OEL0 s m u ∧ NoGICFetch s va) B
      (AArch64_TranslateAddress va acc true size >>= k) := by
  refine ⟨mr_bind _ _ (translateAddress_sideSync va acc true size).1 hmr, fun s m_ref u hu hside => ?_⟩
  rcases hu with ⟨⟨hctrl, hdis, hregs, hinv⟩, hnoGIC⟩
  obtain ⟨dp, hep, hmp⟩ := (translateAddress_sideSync va acc true size).1 u
  have hnp : newEvents u (AArch64_TranslateAddress va acc true size u) = dp := newEvents_of hep
  cases hpu : AArch64_TranslateAddress va acc true size u with
  | error e t =>
    rw [bind_err hpu] at hside ⊢
    have h1 := (orig_translateAddress hTE va acc true size hacc).2 s m_ref u
      ⟨hctrl, hdis, hregs, hinv⟩ (by rw [hpu]; exact hside)
    rw [hpu] at h1
    exact ⟨h1.1, (fun _ _ h => by cases h), h1.2.2⟩
  | ok ad t =>
    rw [bind_ok hpu] at hside ⊢
    rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨df, hef, hmf⟩ := hmr ad t
    have htot : (finSt (k ad t)).events.toList = u.events.toList ++ (dp ++ df) := by
      rw [hef, hep, List.append_assoc]
    have hntot : newEvents u (k ad t) = dp ++ df := newEvents_of htot
    have hnf : newEvents t (k ad t) = df := newEvents_of hef
    rw [hntot, side_append] at hside
    have hside_p : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc true size u)) := by
      rw [hnp]; exact hside.1
    obtain ⟨c, hc⟩ := hctrl.cfgAll va
    have hscope : SupplyScopeV2 {u with mem := m_ref} va acc c :=
      supplyScopeV2_of_originInScope (hctrl.inScope u m_ref va acc c hregs hinv hc hacc.1 hacc.2.1 hacc.2.2.1 hacc.2.2.2)
    obtain ⟨ad_ref, t_ref, alt, _, hsync, _, hm_replay, halt, hagree, hra, hm_upd, hcls_p, httw_p⟩ :=
      translateAddress_side_origins hTE (s := s) hscope hside_p
    rw [hpu] at hsync
    dsimp only [withMem] at hsync
    simp only [EStateM.Result.ok.injEq] at hsync
    obtain ⟨rfl, ht_eq⟩ := hsync
    have ht_regs : t.regs = t_ref.regs := by rw [ht_eq]
    have hcfg_same : ∀ x, cfgAt {u with mem := m_ref} x = cfgAt s x :=
      hctrl.cfgSame {u with mem := m_ref} hregs
    have hregs' : OriginRegsEq s.regs t.regs :=
      originRegsEq_of_regs ht_regs (originRegsEq_of_regsAfter hregs hra)
    have hinv' : TakenMem s (replayWrites dp m_ref) := by
      rw [← hnp, ← hm_replay, hm_upd]
      exact takenMem_applyUpdate hinv hc halt (fun x c' hc' => hctrl.cfgUniform x va c' c hc' hc)
    have hfacts : IsFault ad = false →
        ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
        ad.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat := by
      intro hnfault
      have hag := hagree.2
      cases hout : alt.outcome with
      | fault k lv =>
        rw [hout] at hag
        unfold IsFault at hnfault
        rw [hag.1] at hnfault
        cases k <;> exact absurd hnfault (by decide)
      | ok pa attrs nG gp =>
        rw [hout] at hag
        have hpa : ad.paddress.address.toNat = pa := hag.2.1
        rw [hpa]
        refine ⟨ok_pa_mod4096 halt hout, ?_⟩
        have hacc_eq : accessOf acc true = { fetch := true, read := false, write := false, aligned := true } := by
          unfold accessOf
          simp [hif, hr, hw]; rfl
        have halt_sm : alt ∈ (translate c (memOf { s with mem := m_ref })
            { fetch := true, read := false, write := false, aligned := true } va).alts := by
          rw [← hacc_eq]; exact halt
        obtain ⟨alt0, halt0, attrs0, nG0, gp0, hout0⟩ := fetch_ok_before hinv hc halt_sm hout
        exact hnoGIC c hc alt0 halt0 pa attrs0 nG0 gp0 hout0
    have hside_k : Side armCls t.mem (replayWrites dp m_ref) (newEvents t (k ad t)) := by
      rw [hnf, hmp]; exact hside.2
    have h2 := (hk s ad hfacts).2 s (replayWrites dp m_ref) t
      ⟨rfl, hctrl, hdis, hregs', hinv'⟩ hside_k
    have httw_s : TTWWritesInWalk s dp := by
      rw [← hnp]
      exact ttwWritesInWalk_of_takenMem hinv hcfg_same httw_p
    have hcls_s : ClsTouchesEl0 s dp := by
      rw [← hnp]; exact hcls_p
    refine ⟨⟨?_, ?_⟩, ?_, fun _ => h2.2.2 (oel0_idle ⟨hctrl, hdis, hregs', hinv'⟩)⟩
    · rw [hntot]; exact clsTouchesEl0_append hcls_s (by rw [← hnf]; exact h2.1.1)
    · rw [hntot]; exact ttwWritesInWalk_append httw_s (by rw [← hnf]; exact h2.1.2)
    · intro b fin hfin
      rw [hntot, replayWrites_append, ← hnf]
      exact h2.2.1 b fin hfin

private theorem bind_assoc_ifetch {A B : OPred} {α β γ : Type}
    (p : M α) (f : α → M β) (g : β → M γ)
    (h : Orig A B (p >>= fun a => f a >>= g)) :
    Orig A B ((p >>= f) >>= g) := by
  have he : ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := by
    funext s; simp only [Bind.bind, EStateM.bind]; cases p s <;> rfl
  rw [he]; exact h

private theorem bind_pure_ifetch {A B : OPred} {α β : Type} (a : α) (f : α → M β)
    (h : Orig A B (f a)) : Orig A B ((pure a : M α) >>= f) := h

/-- `AArch64_MemSingle_read__1` for aligned 4-byte `IFETCH` under `NoGICFetch`. -/
theorem orig_memSingle_read_ifetch (hTE : SupplyTranslateEquiv) (deps : MemSingleReadDeps)
    (address : BitVec 64) (accdesc_in : AccessDescriptor) (ispair : Bool)
    (hacc : AccInScopeV2 accdesc_in)
    (hif : accdesc_in.acctype = .AccessType_IFETCH)
    (hr : accdesc_in.read = false) (hw : accdesc_in.write = false) :
    Orig (fun s m u => OEL0 s m u ∧ NoGICFetch s address) OEL0
      (AArch64_MemSingle_read__1 address 4 accdesc_in true ispair) := by
  have hmr_bv : ∀ l n, MemReify (undefined_bitvector_at l n) := fun l n => (deps.origUndefBV l n).1
  have hmr_b : ∀ l, MemReify (undefined_bool_at l ()) := fun l => (deps.origUndefBool l).1
  have hmr_st : ∀ l, MemReify (undefined_PhysMemRetStatus l ()) := fun l => (deps.origUndefStatus l).1
  have hmr_lse2 : MemReify (HaveLSE2Ext ()) := deps.origHaveLSE2.1
  have hmr_ab : ∀ va f, MemReify (AArch64_Abort va f) := fun va f => (deps.origAbort va f).1
  have hmr_af : ∀ a, MemReify (AlignmentFault a) := fun a => (deps.origAlignFault a).1
  have hmr_cu : ∀ u, MemReify (ConstrainUnpredictableBool u) := fun u => (deps.origCU u).1
  have hmr_imp : ∀ s, MemReify (__IMPDEF_boolean s) := fun s => (deps.origImpdef s).1
  have hmr_er : ∀ st d sz a, MemReify (HandleExternalReadAbort st d sz a) := fun st d sz a => (deps.origExtRead st d sz a).1
  have hmr_tr : ∀ va acc al sz, MemReify (AArch64_TranslateAddress va acc al sz) :=
    fun va acc al sz => (translateAddress_sideSync va acc al sz).1
  have hmr_pmr : ∀ d sz a ti, MemReify (PhysMemRead d sz a ti) :=
    fun d sz a ti => (SSDirect.ArmFull.Functions.PhysMemRead d sz a ti).1
  have hmr_tc := deps.mrTagChecked
  have hmr_ft := deps.mrFailTx
  have hmr_ct := deps.mrCheckTag
  have hmr_tf := deps.mrTagFault
  have hmr_sp := deps.mrSpeLS
  have hmr_tx := deps.mrMemHasTx
  let PF : OPred := fun s m u => OEL0 s m u ∧ NoGICFetch s address
  have hPF_imp : OImp PF OEL0 := fun _ _ _ h => h.1
  have hPF_rs : ORS PF PF := fun _ _ _ _ h hr' => ⟨ors_EE _ _ _ _ h.1 hr', h.2⟩
  have liftPF : ∀ {α : Type} {p : M α}, Orig OEL0 OEL0 p → Orig PF PF p := fun hp =>
    ⟨hp.1, fun s m u hu hside => by
      obtain ⟨h1, h2, h3⟩ := hp.2 s m u hu.1 hside
      exact ⟨h1, fun a t ht => ⟨h2 a t ht, hu.2⟩, h3⟩⟩
  have hclPF : ClosedCore (@Orig PF PF) := {
    pure := fun a => orig_pure a hPF_rs
    bind := fun p f hp hf => orig_bind PF p f hp hf
    throw := orig_throw
    chooseAt := fun q l => orig_chooseAt q l hPF_rs
  }
  unfold AArch64_MemSingle_read__1
  refine orig_assert_bind _ _ _ ?_ (fun _ => ?_); · mr_auto
  refine orig_bind PF _ _ (mapG hclPF _ _ (orig_bind PF _ _ (orig_occ _ hPF_rs) (fun l => liftPF (deps.origUndefBV l _)))) (fun vn => ?_)
  refine orig_bind PF _ _ (liftPF deps.origHaveLSE2) (fun w0 => ?_)
  suffices hpost : _ by
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine bind_assoc_ifetch _ _ _ ?_
      unfold AllInAlignedQuantity
      refine bind_assoc_ifetch _ _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun _ => ?_); · mr_auto
      refine bind_pure_ifetch _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun _ => hpost); · mr_auto
    · refine orig_assert_bind _ _ _ ?_ (fun _ => hpost); · mr_auto
  refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ hPF_imp ?_ ?_; · intro _; mr_auto
  simp only [Bool.false_eq_true, ite_false]
  refine bind_pure_ifetch _ _ ?_
  refine orig_translateAddress_bind_ifetch hTE address accdesc_in 4 hacc hif hr hw _ ?_ ?_; · intro _; mr_auto
  intro hs memaddrdesc hpf
  by_cases hflt : IsFault memaddrdesc = true
  · rw [ite_eq_left hflt]
    exact orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ =>
      ⟨by mr_auto, fun _ _ _ h => h.elim⟩)
  · have hnf : IsFault memaddrdesc = false := Bool.eq_false_iff.mpr hflt
    rw [ite_eq_right hflt]
    have hnoGIC_pa : memaddrdesc.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat := (hpf hnf).2
    refine orig_haveTME_bind _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_readIdle_bind _ (fun _ _ _ h => oel0_idle h.2) ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBool l))) (fun atomic0 => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ =>
      orig_ite _ _ _ (fun _ =>
        orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origCU _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))) (fun _ =>
        orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origAlignFault _)) (fun _ => orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ => orig_pure _ (fun _ _ _ _ h _ => h.elim)))) (fun _ => orig_pure _ (ors_at hs))))
      (fun _ => orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ => oel0At_of_oel0 (deps.origImpdef _))))) (fun atomic => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefStatus l))) (fun memstatus0 => ?_)
    refine orig_weaken _ ?_ (oimp_refl (OEL0At hs)) (oel0At_to_oel0 (hs := hs))
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · -- Branch 1: single atomic 4-byte PhysMemRead
      refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _
        (orig_physMemRead_ifetch_noGIC memaddrdesc 4 accdesc_in none hs hif (fun _ => hnoGIC_pa))) (fun _ => ?_)
      refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
    · refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
      · -- Branch 2: size = 8 ∨ size = 16 (impossible since size = 4)
        refine orig_assert_bind _ _ _ ?_ (fun h4 => ?_); · mr_auto
        exact absurd h4 (by decide)
      · -- Branch 3: byte-by-byte loop (size = 1 < 4, so GIC check is never taken)
        refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
        refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
        show Orig (OEL0At hs) (OEL0At hs) (IntRange.forIn' _ _ _)
        unfold IntRange.forIn'
        refine orig_intLoop_inv (ors_at hs) (fun (_ : Int) (_ : AddressDescriptor × PhysMemRetStatus × BitVec (8 * 4)) => True) _ _ ?_ (fun i hi lv _ => ?_) _ _ _ trivial
        · intro _ _ _; mr_auto
        refine ⟨?_, fun _ _ _ _ _ r _ _ => by cases r <;> trivial⟩
        refine orig_bind (OEL0At hs) _ _
          (orig_physMemRead_ifetch_noGIC lv.1 1 accdesc_in none hs hif (fun h => by omega)) (fun _ => ?_)
        refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))

/-- `OEL0S` plus `NoGICFetch` at the current `_PC` (`u.regs._PC`). -/
def OEL0Fetch : OPred := fun s m u =>
  OEL0S s m u ∧ NoGICFetch s (Register._PC.get u.regs)

theorem origS_memSingle_read_ifetch (address : BitVec 64) (accdesc : AccessDescriptor)
    (hacc : AccInScopeV2 accdesc)
    (hif : accdesc.acctype = .AccessType_IFETCH)
    (hr : accdesc.read = false) (hw : accdesc.write = false) :
    OrigS OEL0S (fun s m u => OEL0S s m u ∧ NoGICFetch s address) OEL0S
      (AArch64_MemSingle_read address 4 accdesc true) := by
  unfold AArch64_MemSingle_read
  have horig : Orig (fun s m u => OEL0S s m u ∧ NoGICFetch s address) OEL0S
      ((Sail.BitVec.castWidth (m := 4 * 8)) <$> AArch64_MemSingle_read__1 address 4 accdesc true false) := by
    refine ⟨mr_map _ _ (RLDirect.ArmFull.Functions.AArch64_MemSingle_read__1 address 4 accdesc true false).1,
      fun s m u hu hside => ?_⟩
    have hsup : OriginsSupply := hu.1.1
    have h1 := orig_memSingle_read_ifetch hsup.1 (memSingleReadDeps hsup)
      address accdesc false hacc hif hr hw
    have h2 : Orig (fun s m u => OEL0 s m u ∧ NoGICFetch s address) OEL0
        ((Sail.BitVec.castWidth (m := 4 * 8)) <$> AArch64_MemSingle_read__1 address 4 accdesc true false) :=
      orig_bind OEL0 _ _ h1 (fun _ => orig_pure _ ors_EE)
    obtain ⟨hlog, hok, hid⟩ := h2.2 s m u ⟨hu.1.2, hu.2⟩ hside
    exact ⟨hlog, fun a t ht => ⟨hsup, hok a t ht⟩, hid⟩
  refine ⟨horig, fun s m u hu _ e t ht => ?_⟩
  have hns : NoSEE ((Sail.BitVec.castWidth (m := 4 * 8)) <$> AArch64_MemSingle_read__1 address 4 accdesc true false) := by
    change NoSEE (AArch64_MemSingle_read__1 address 4 accdesc true false >>= fun a => pure (Sail.BitVec.castWidth (m := 4 * 8) a))
    exact nosee_bind _ _ (nosee_memSingle_read__1 address 4 accdesc true false) (fun _ => nosee_pure _)
  intro hsee; exact absurd (hns u e t ht) (by rw [hsee]; decide)

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
