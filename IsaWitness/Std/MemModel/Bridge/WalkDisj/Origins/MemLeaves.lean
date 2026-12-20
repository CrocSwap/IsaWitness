/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Leaves
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Closure

@[expose] public noncomputable section
/-!
# D2731: `Orig` proofs for physical memory leaves and `OkWritePage` backward transport

1. `el0Perms_of_descStep` & `okWritePage_before`: `TakenMem s m` transports `OkWritePage` back to
   initial state `s`.
2. `orig_physMemRead_el0` & `orig_physMemWrite_el0`: `PhysMemRead`/`PhysMemWrite` on EL0 bytes
   (excluding GIC via `OriginControls.noGICData`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-! ## `OkWritePage` backward transport across `TakenInv` -/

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

private theorem el0Perms_r_of_descStep {c : Cfg} {t : TablePerms} {d d' : BitVec 64}
    (hs : IsaWitness.Std.Cycle.DescStep c d d') :
    (c.el0Perms t d'.toNat).r = (c.el0Perms t d.toNat).r := by
  obtain ⟨hf, _, _, hdbm⟩ := hs
  have h51 : d'.toNat.testBit 51 = d.toNat.testBit 51 := hf 51 (by omega) (by omega)
  have hdb : c.dbmWritable d'.toNat = c.dbmWritable d.toNat := by
    unfold Cfg.dbmWritable; rw [h51]
  have h6 : d'.toNat.testBit 6 = d.toNat.testBit 6 := hf 6 (by omega) (by omega)
  unfold Cfg.el0Perms
  rw [hdb]
  by_cases hd : c.dbmWritable d.toNat = true
  · simp only [hd, ite_true]
    have hbit : (field d'.toNat 7 6 &&& 1) = (field d.toNat 7 6 &&& 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_and]
      cases i with
      | zero =>
        unfold field
        simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h6]
      | succ i' =>
        have h10 : Nat.testBit 1 (i' + 1) = false := by
          change Nat.testBit 1 (Nat.succ i') = false
          simp [Nat.testBit_succ]
        simp [h10]
    rw [hbit]
  · simp only [hd, ite_false]
    have h7 : d'.toNat.testBit 7 = d.toNat.testBit 7 := by
      rcases hdbm with h | h
      · exact absurd h hd
      · exact h
    have hf76 : field d'.toNat 7 6 = field d.toNat 7 6 :=
      field_eq_of_testBit fun k hlo hhi => by
        have hk : k = 6 ∨ k = 7 := by omega
        rcases hk with rfl | rfl <;> assumption
    rw [hf76]

private def WalkRel (c : Cfg)
    (w1 w2 : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)) : Prop :=
  w2.1 = w1.1 ∧
  match w1.2, w2.2 with
  | .error e1, .error e2 => e1 = e2
  | .ok (lv1, a1, d1, t1), .ok (lv2, a2, d2, t2) =>
      lv1 = lv2 ∧ a1 = a2 ∧ t1 = t2 ∧ IsaWitness.Std.Cycle.DescStep c d1 d2
  | _, _ => False

private theorem walkRel_err {c : Cfg} {rs : List Nat} {e : FaultKind × Nat} :
    WalkRel c (rs, .error e) (rs, .error e) := ⟨rfl, rfl⟩

private theorem walkRel_cons {c : Cfg} {a : Nat}
    {w1 w2 : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)}
    (h : WalkRel c w1 w2) : WalkRel c (a :: w1.1, w1.2) (a :: w2.1, w2.2) :=
  ⟨congrArg (a :: ·) h.1, h.2⟩

private theorem walkFrom_descStep (c : Cfg) (m m' : PhysMem) (va : BitVec 64) :
    ∀ fuel level base t,
      (∀ a ∈ (c.walkFrom m va fuel level base t).1,
        IsaWitness.Std.Cycle.DescStep c (readDesc m c.ee a) (readDesc m' c.ee a)) →
      WalkRel c (c.walkFrom m va fuel level base t) (c.walkFrom m' va fuel level base t)
  | 0, _, _, _, _ => walkRel_err
  | fuel + 1, level, base, t, hstep => by
    unfold Cfg.walkFrom at hstep ⊢
    dsimp only at hstep ⊢
    by_cases hoa : c.oaOutOfRange (c.descAddr level base va) = true
    · simp only [hoa, ite_true]; exact walkRel_err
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
      · simp only [h0, hb0, ite_true]; exact walkRel_err
      · simp only [h0, hb0] at hstep ⊢
        by_cases htbl : (d1.toNat.testBit 1 && (level != 3)) = true
        · simp only [h1, htbl, ite_true] at hstep ⊢
          rw [nextTable_of_flagsOnly hf, tablePerms_add_of_flagsOnly hf]
          have hsub : ∀ a ∈ (c.walkFrom m va fuel (level + 1) (c.nextTable d1.toNat)
              (if c.hpd then t else t.add d1.toNat)).1,
              IsaWitness.Std.Cycle.DescStep c (readDesc m c.ee a) (readDesc m' c.ee a) :=
            fun a ha => hstep a (List.mem_cons_of_mem _ ha)
          exact walkRel_cons (walkFrom_descStep c m m' va fuel (level + 1)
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
            · simp only [hc1, ite_true]; exact walkRel_err
            · simp only [hc1]
              by_cases hc2 : ((level < 3) && d1.toNat.testBit 16 && c.nTFault) = true
              · simp only [hc2, ite_true]; exact walkRel_err
              · simp only [hc2]
                by_cases hc3 : c.oaOutOfRange (c.outputAddr level (c.leafBase level d1.toNat)
                    d1.toNat va) = true
                · simp only [hc3, ite_true]; exact walkRel_err
                · simp only [hc3]
                  by_cases hc4 : (!d1.toNat.testBit 10 && !c.ha) = true
                  · simp only [hc4, ite_true]; exact walkRel_err
                  · simp only [hc4]; exact ⟨rfl, rfl, rfl, rfl, hcur⟩
          · simp only [hblk]; exact walkRel_err

/-- Under `TakenInv s t`, the data-read translation walk's `reads` list is unchanged. -/

private theorem field_7_6_eq (d1 d2 : Nat)
    (h6 : d2.testBit 6 = d1.testBit 6) (h7 : d2.testBit 7 = d1.testBit 7) :
    field d2 7 6 = field d1 7 6 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold field
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hi : i < 2
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [h6, h7]
  · simp [hi]

private theorem field_7_6_and1_eq (d1 d2 : Nat) (h6 : d2.testBit 6 = d1.testBit 6) :
    (field d2 7 6 &&& 1) = (field d1 7 6 &&& 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  cases i with
  | zero =>
    unfold field
    simp [h6]
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false := by
      have : (1 : Nat) < 2 ^ (k + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Nat.testBit_lt_two_pow this
    simp [h1]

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

theorem el0Perms_of_descStep {c : Cfg} {d1 d2 : BitVec 64} (tp : TablePerms)
    (h : DescStep c d1 d2) :
    c.el0Perms tp d2.toNat = c.el0Perms tp d1.toNat := by
  have h51 : d2.toNat.testBit 51 = d1.toNat.testBit 51 := h.1 51 (by omega) (by omega)
  have h6 : d2.toNat.testBit 6 = d1.toNat.testBit 6 := h.1 6 (by omega) (by omega)
  have h54 : d2.toNat.testBit 54 = d1.toNat.testBit 54 := h.1 54 (by omega) (by omega)
  have hdbm : c.dbmWritable d2.toNat = c.dbmWritable d1.toNat := by
    unfold Cfg.dbmWritable; rw [h51]
  have hap : (if c.dbmWritable d2.toNat then field d2.toNat 7 6 &&& 1 else field d2.toNat 7 6) =
      (if c.dbmWritable d1.toNat then field d1.toNat 7 6 &&& 1 else field d1.toNat 7 6) := by
    rw [hdbm]
    rcases h.2.2.2 with hdb | h7
    · simp only [hdb, ite_true]; exact field_7_6_and1_eq d1.toNat d2.toNat h6
    · cases hdb : c.dbmWritable d1.toNat
      · simp only [Bool.false_eq_true, ite_false]; exact field_7_6_eq d1.toNat d2.toNat h6 h7
      · simp only [ite_true]; exact field_7_6_and1_eq d1.toNat d2.toNat h6
  unfold Cfg.el0Perms
  dsimp only
  rw [hap, h54]

theorem okWritePage_before {s t : State} (inv : TakenInv s t)
    (same : ∀ x, cfgAt t x = cfgAt s x) {a : Nat}
    (hw : OkWritePage t a) : OkWritePage s a := by
  obtain ⟨va, c, acc, hc_t, hacc_w, alt, halt, pa, attrs, nG, gp, hok, hpage⟩ := hw
  have hc : cfgAt s va = some c := by rw [← same va]; exact hc_t
  refine ⟨va, c, acc, hc, hacc_w, ?_⟩
  have hds := inv.2.2.1 va c acc hc
  unfold translate at hds halt ⊢
  by_cases hcond : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · simp only [hcond, ite_true] at halt
    rcases List.mem_singleton.mp halt with rfl
    cases hok
  · simp only [hcond, Bool.false_eq_true, ite_false] at hds halt ⊢
    have hstep : ∀ addr ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1,
        DescStep c (readDesc (memOf s) c.ee addr) (readDesc (memOf t) c.ee addr) := by
      intro addr ha
      apply hds addr
      generalize hw1 : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = w1 at ha ⊢
      rcases w1 with ⟨r1, res1⟩
      cases res1 <;> exact ha
    have hwalk := (walkFrom_descStep c (memOf s) (memOf t) va 4 c.startLevel c.tableBase0 {} hstep).2
    generalize hw1 : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = w1 at hwalk ⊢
    generalize hw2 : c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {} = w2 at hwalk halt
    rcases w1 with ⟨r1, res1⟩
    rcases w2 with ⟨r2, res2⟩
    cases res1 with
    | error e1 =>
      cases res2 with
      | error e2 =>
        dsimp only at halt
        rcases List.mem_singleton.mp halt with rfl
        cases hok
      | ok _ => exact hwalk.elim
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
              exact ⟨_, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), _, _, _, _, rfl, hpage⟩
          · rw [ite_eq_right hindev] at halt ⊢
            by_cases hpf : (if acc.fetch = true then !(c.el0Perms tp1 d1.toNat).x
                else acc.read && !(c.el0Perms tp1 d1.toNat).r || acc.write && !(c.el0Perms tp1 d1.toNat).w) = true
            · rw [ite_eq_left hpf] at halt
              exact absurd hok (hfl_eq .permission alt halt)
            · rw [ite_eq_right hpf] at halt ⊢
              rcases List.mem_singleton.mp halt with rfl
              rw [hoa_eq] at hok
              cases hok
              exact ⟨_, List.mem_singleton.mpr rfl, _, _, _, _, rfl, hpage⟩

/-! ## `OkWritePage` backward transport across `TakenInv` -/

/-! ## `PhysMemRead` and `PhysMemWrite` on EL0 bytes -/

theorem orig_physMemRead_el0 (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hs : State)
    (hbytes : ∀ a, desc.paddress.address.toNat ≤ a → a < desc.paddress.address.toNat + size →
      IsEl0ReadByte hs a) :
    Orig (fun s m u => s = hs ∧ OEL0 s m u) OEL0 (PhysMemRead desc size accdesc ti) := by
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
    have hel0 : IsEl0ReadByte hs desc.paddress.address.toNat :=
      hbytes desc.paddress.address.toNat (Nat.le_refl _) (by omega)
    refine ⟨by simp only [hgic, ite_true] at hmr; exact hmr, fun s m u hu _ => ?_⟩
    rcases hu with ⟨rfl, ho⟩
    exact absurd hsh (ho.1.noGICData desc.paddress.address.toNat hel0)
  · split
    · exact orig_pure _ (fun _ _ _ _ hu h => ors_EE _ _ _ _ hu.2 h)
    · refine orig_bind OEL0 _ _ (orig_memRead_el0 _ hs hbytes) (fun _ => orig_pure _ ors_EE)

theorem orig_physMemWrite_el0 (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (data : BitVec (8 * size)) (hs : State)
    (hnonTTW : ∀ u, AccessDescriptor_to_Access_kind accdesc ≠ .AK_ttw u)
    (hbytes : ∀ a, desc.paddress.address.toNat ≤ a → a < desc.paddress.address.toNat + size →
      OkWritePage hs a ∧ IsEl0ReadByte hs a) :
    Orig (fun s m u => s = hs ∧ OEL0 s m u) OEL0 (PhysMemWrite desc size accdesc ti data) := by
  have hmr : MemReify (PhysMemWrite desc size accdesc ti data) :=
    (SSDirect.ArmFull.Functions.PhysMemWrite desc size accdesc ti data).1
  unfold PhysMemWrite at hmr ⊢
  dsimp only at hmr ⊢
  split
  · rename_i hgic
    have h4 : size = 4 := by
      have h1 := (Bool.and_eq_true _ _).mp hgic
      simpa [beq_iff_eq] using h1.1
    have hsh : desc.paddress.address.toNat >>> 16 = GIC_BASE.toNat :=
      pa_shift16_of_gic_eq desc.paddress.address ((Bool.and_eq_true _ _).mp hgic).2
    have hel0 : IsEl0ReadByte hs desc.paddress.address.toNat :=
      (hbytes desc.paddress.address.toNat (Nat.le_refl _) (by omega)).2
    refine ⟨by simp only [hgic, ite_true] at hmr; exact hmr, fun s m u hu _ => ?_⟩
    rcases hu with ⟨rfl, ho⟩
    exact absurd hsh (ho.1.noGICData desc.paddress.address.toNat hel0)
  · split
    · exact orig_pure _ (fun _ _ _ _ hu h => ors_EE _ _ _ _ hu.2 h)
    · refine orig_bind OEL0 _ _ (orig_memWrite_el0 _ hs hnonTTW hbytes) (fun _ => orig_pure _ ors_EE)

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
