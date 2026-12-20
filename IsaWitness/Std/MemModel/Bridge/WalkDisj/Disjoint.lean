/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Perm
public import IsaWitness.Std.MemModel.Bridge.ExecVal
public import IsaWitness.Std.MemModel.Bridge.ReadLogged
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section

/-!
# D2697 1c(ii)(b): Classified / translation-walk byte disjointness

Generic byte separation between EL0 classified (`armCls`) memory accesses and EL0 translation-table
walk bytes, with no new premise beyond `ReadDescDisj` (definitionally identical to
`UserReadMap.ReadDescDisjoint`, `D-READDESCDISJ`) plus `TakenInv`:
* Every successful EL0 stage-1 data access (read, write, or RMW) reaches an EL0-readable PA
  (`isEl0ReadByte_of_data`, via `Perm.lean` Part (a)).
* Under `ReadDescDisj s`, every EL0-readable / EL0-data byte is disjoint from every byte of
  every descriptor read by any EL0 translation walk (`el0ReadByte_disj_walkByte`,
  `el0DataByte_disj_walkByte`, `el0WritePA_disj_walkByte`).
* Across intermediate states of an EL0 cycle related by `TakenInv`, both EL0 data bytes and
  walk descriptor bytes transport back to the initial state `s`, so classified accesses and
  walk writes at different points in the same cycle remain byte-disjoint
  (`el0DataByte_disj_walkByte_taken`).
* Under `TranslateEquiv`, every `.memWrite` logged by `AArch64_TranslateAddress` writes only
  `IsWalkByte s` bytes (`translate_memWrite_in_walkByte`).
* Combining with `OnlyTTWUnclassified` (`1b`) discharges `Thread.CoveredTTW armCls log`
  (`coveredTTW_of_walkDisj`) and `Bridge.exec_val_ttw` (`exec_val_ttw_of_walkDisj`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj
set_option autoImplicit false

/-! ## Byte-level predicates -/

/-- Disjointness of EL0-readable bytes from EL0 translation-walk descriptors (`D-READDESCDISJ`,
definitionally identical to `IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint`). -/
def ReadDescDisj (s : State) : Prop :=
  ∀ (x y : BitVec 64) (c : Cfg) (pa : Nat), cfgAt s y = some c →
    el0ReadPA? s x = some pa →
    ∀ a ∈ (translate c (memOf s) ⟨false, true, false, true⟩ y).reads, ∀ i < 8, pa ≠ a + i

/-- Physical byte `a` lies inside an 8-byte descriptor read by some EL0 translation walk in `s`. -/
def IsWalkByte (s : State) (a : Nat) : Prop :=
  ∃ (y : BitVec 64) (c : Cfg) (d : Nat),
    cfgAt s y = some c ∧
    d ∈ (translate c (memOf s) ⟨false, true, false, true⟩ y).reads ∧
    d ≤ a ∧ a < d + 8

/-- Physical byte `a` is reached by an EL0 data read in `s`. -/
def IsEl0ReadByte (s : State) (a : Nat) : Prop :=
  ∃ x : BitVec 64, el0ReadPA? s x = some a

/-- Physical byte `a` is reached by some successful EL0 stage-1 data access (read, write, or RMW;
aligned or unaligned) in `s`. -/
def IsEl0DataByte (s : State) (a : Nat) : Prop :=
  ∃ (x : BitVec 64) (c : Cfg) (ac : Access) (alt : Alt) (at_ : Attrs) (ng gp : Bool),
    cfgAt s x = some c ∧ ac.fetch = false ∧ (ac.read = true ∨ ac.write = true) ∧
    alt ∈ (translate c (memOf s) ac x).alts ∧ alt.outcome = .ok a at_ ng gp

/-! ## Core disjointness from `ReadDescDisj` + Part (a) -/

/-- Every EL0 data-accessible byte is EL0-readable (uses Part (a) for writes). -/
theorem isEl0ReadByte_of_data {s : State} {a : Nat} (h : IsEl0DataByte s a) :
    IsEl0ReadByte s a := by
  obtain ⟨x, c, ac, alt, at_, ng, gp, hc, hf, hrw, halt, hok⟩ := h
  exact ⟨x, el0ReadPA_of_data_ok s x c ac hc hf hrw halt hok⟩

/-- Every EL0-writable physical byte is EL0-readable. -/
theorem isEl0ReadByte_of_writePA {s : State} {x : BitVec 64} {a : Nat}
    (h : IsaWitness.Std.Leak.el0WritePA? s x = some a) : IsEl0ReadByte s a :=
  ⟨x, el0ReadPA_of_el0WritePA s x h⟩

/-- Under `ReadDescDisj s`, an EL0-readable byte is disjoint from every walk descriptor byte. -/
theorem el0ReadByte_disj_walkByte {s : State} (hdis : ReadDescDisj s) {a : Nat}
    (hr : IsEl0ReadByte s a) : ¬ IsWalkByte s a := by
  rintro ⟨y, c, d, hc, hd, hlo, hhi⟩
  obtain ⟨x, hx⟩ := hr
  have hne := hdis x y c a hc hx d hd (a - d) (by omega)
  omega

/-- Under `ReadDescDisj s`, any EL0 data byte (read or write) is disjoint from every walk
descriptor byte. -/
theorem el0DataByte_disj_walkByte {s : State} (hdis : ReadDescDisj s) {a : Nat}
    (hd : IsEl0DataByte s a) : ¬ IsWalkByte s a :=
  el0ReadByte_disj_walkByte hdis (isEl0ReadByte_of_data hd)

/-- Under `ReadDescDisj s`, any EL0-writable PA is disjoint from every walk descriptor byte. -/
theorem el0WritePA_disj_walkByte {s : State} (hdis : ReadDescDisj s) {x : BitVec 64} {a : Nat}
    (hw : IsaWitness.Std.Leak.el0WritePA? s x = some a) : ¬ IsWalkByte s a :=
  el0ReadByte_disj_walkByte hdis (isEl0ReadByte_of_writePA hw)

/-- Any byte of any descriptor read by `translate c (memOf s) ac y` (for any access kind `ac`,
including instruction fetches) is an `IsWalkByte s`. -/
theorem isWalkByte_of_any_read {s : State} {y : BitVec 64} {c : Cfg} {ac : Access} {d a : Nat}
    (hc : cfgAt s y = some c) (hd : d ∈ (translate c (memOf s) ac y).reads)
    (hlo : d ≤ a) (hhi : a < d + 8) : IsWalkByte s a :=
  ⟨y, c, d, hc, reads_subset_read c (memOf s) ac y hd, hlo, hhi⟩

/-- Any byte of a `LeafUpdate` produced by `translate c (memOf s) ac y` is an `IsWalkByte s`. -/
theorem isWalkByte_of_leafUpdate {s : State} {y : BitVec 64} {c : Cfg} {ac : Access}
    {alt : Alt} {u : LeafUpdate} {a : Nat}
    (hc : cfgAt s y = some c) (halt : alt ∈ (translate c (memOf s) ac y).alts)
    (hu : alt.update = some u) (hlo : u.addr ≤ a) (hhi : a < u.addr + 8) : IsWalkByte s a :=
  ⟨y, c, u.addr, hc, update_addr_mem_reads c (memOf s) ac y halt hu, hlo, hhi⟩

/-! ## Self-contained `TakenInv` transport (zero `Export` imports, zero typeclass assumptions) -/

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
theorem takenInv_reads_eq {s t : State} (inv : IsaWitness.Std.Cycle.TakenInv s t)
    {y : BitVec 64} {c : Cfg} (hc : cfgAt s y = some c) :
    (translate c (memOf t) ⟨false, true, false, true⟩ y).reads =
      (translate c (memOf s) ⟨false, true, false, true⟩ y).reads := by
  have hds := inv.2.2.1 y c ⟨false, true, false, true⟩ hc
  unfold translate at hds ⊢
  split at hds
  · rename_i h; simp [h]
  · rename_i h; simp only [h]
    have hstep : ∀ a ∈ (c.walkFrom (memOf s) y 4 c.startLevel c.tableBase0 {}).1,
        IsaWitness.Std.Cycle.DescStep c (readDesc (memOf s) c.ee a) (readDesc (memOf t) c.ee a) := by
      intro a ha
      apply hds a
      generalize hw : c.walkFrom (memOf s) y 4 c.startLevel c.tableBase0 {} = w at ha ⊢
      rcases w with ⟨reads, res⟩
      cases res <;> exact ha
    have hw := (walkFrom_descStep c (memOf s) (memOf t) y 4 c.startLevel c.tableBase0 {} hstep).1
    generalize h1 : c.walkFrom (memOf t) y 4 c.startLevel c.tableBase0 {} = w1 at hw ⊢
    generalize h2 : c.walkFrom (memOf s) y 4 c.startLevel c.tableBase0 {} = w2 at hw ⊢
    rcases w1 with ⟨r1, res1⟩
    rcases w2 with ⟨r2, res2⟩
    cases res1 <;> cases res2 <;> exact hw

/-- Under `TakenInv s t` with unchanged `cfgAt`, any EL0-readable PA at `t` was already
EL0-readable at `s` with the same PA. -/
theorem el0ReadPA_before_taken {s t : State} (inv : IsaWitness.Std.Cycle.TakenInv s t)
    {x : BitVec 64} (same : cfgAt t x = cfgAt s x) {pa : Nat}
    (hp : el0ReadPA? t x = some pa) : el0ReadPA? s x = some pa := by
  unfold el0ReadPA? at hp ⊢
  rw [same] at hp
  generalize hc : cfgAt s x = oc at hp ⊢
  cases oc with
  | none => simp [Bind.bind, Option.bind] at hp
  | some c =>
    simp only [Bind.bind, Option.bind] at hp ⊢
    have hds := inv.2.2.1 x c ⟨false, true, false, true⟩ hc
    unfold translate at hds hp ⊢
    by_cases hcond : (c.epd || c.vaOutOfRange ⟨false, true, false, true⟩ x || c.e0pd) = true
    · simp [hcond, okResult] at hp
    · simp only [hcond] at hds hp ⊢
      have hstep : ∀ a ∈ (c.walkFrom (memOf s) x 4 c.startLevel c.tableBase0 {}).1,
          IsaWitness.Std.Cycle.DescStep c (readDesc (memOf s) c.ee a) (readDesc (memOf t) c.ee a) := by
        intro a ha
        apply hds a
        generalize hw : c.walkFrom (memOf s) x 4 c.startLevel c.tableBase0 {} = w at ha ⊢
        rcases w with ⟨reads, res⟩
        cases res <;> exact ha
      have hwalk := (walkFrom_descStep c (memOf s) (memOf t) x 4 c.startLevel c.tableBase0 {} hstep).2
      generalize hw1 : c.walkFrom (memOf s) x 4 c.startLevel c.tableBase0 {} = w1 at hwalk ⊢
      generalize hw2 : c.walkFrom (memOf t) x 4 c.startLevel c.tableBase0 {} = w2 at hwalk hp
      rcases w1 with ⟨r1, res1⟩
      rcases w2 with ⟨r2, res2⟩
      cases res1 with
      | error e1 =>
        cases res2 with
        | error e2 => simp [okResult] at hp
        | ok _ => exact hwalk.elim
      | ok leaf1 =>
        rcases leaf1 with ⟨lv1, a1, d1, tp1⟩
        cases res2 with
        | error _ => exact hwalk.elim
        | ok leaf2 =>
          rcases leaf2 with ⟨lv2, a2, d2, tp2⟩
          obtain ⟨rfl, rfl, rfl, hdesc⟩ := hwalk
          have hpr : (c.el0Perms tp1 d2.toNat).r = (c.el0Perms tp1 d1.toNat).r :=
            el0Perms_r_of_descStep hdesc
          have hoa : c.outputAddr lv1 (c.leafBase lv1 d2.toNat) d2.toNat x =
              c.outputAddr lv1 (c.leafBase lv1 d1.toNat) d1.toNat x :=
            outputAddr_of_flagsOnly hdesc.1
          dsimp only at hp ⊢
          cases hpr1 : (c.el0Perms tp1 d1.toNat).r
          · rw [hpr1] at hpr
            simp only [hpr, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false,
              Bool.false_eq_true, ite_true, ite_false] at hp
            cases haf2 : (c.ha && !d2.toNat.testBit 10) <;> simp [haf2, okResult, List.flatMap] at hp
          · rw [hpr1] at hpr
            simp only [hpr, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
              Bool.false_eq_true, ite_false, okResult] at hp ⊢
            simp only [hoa] at hp ⊢
            exact hp

/-- EL0-readable bytes at an intermediate cycle state `t` (`TakenInv s t`) were already EL0-readable
at the initial state `s`. -/
theorem isEl0ReadByte_before {s t : State} (inv : IsaWitness.Std.Cycle.TakenInv s t)
    (same : ∀ x, cfgAt t x = cfgAt s x) {a : Nat} (h : IsEl0ReadByte t a) :
    IsEl0ReadByte s a := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, el0ReadPA_before_taken inv (same x) hx⟩

/-- EL0 data bytes (read or write) at an intermediate cycle state `t` (`TakenInv s t`) were already
EL0-readable at the initial state `s`. -/
theorem isEl0DataByte_before {s t : State} (inv : IsaWitness.Std.Cycle.TakenInv s t)
    (same : ∀ x, cfgAt t x = cfgAt s x) {a : Nat} (h : IsEl0DataByte t a) :
    IsEl0ReadByte s a :=
  isEl0ReadByte_before inv same (isEl0ReadByte_of_data h)

/-- EL0 walk descriptor bytes at an intermediate cycle state `t` (`TakenInv s t`) were already
walk descriptor bytes at the initial state `s`. -/
theorem isWalkByte_before {s t : State} (inv : IsaWitness.Std.Cycle.TakenInv s t)
    (same : ∀ y, cfgAt t y = cfgAt s y) {a : Nat} (h : IsWalkByte t a) :
    IsWalkByte s a := by
  obtain ⟨y, c, d, hc, hd, hlo, hhi⟩ := h
  rw [same y] at hc
  rw [takenInv_reads_eq inv hc] at hd
  exact ⟨y, c, d, hc, hd, hlo, hhi⟩

/-- Across any two intermediate states `t1, t2` of a cycle related to `s` by `TakenInv`, an
EL0-readable byte at `t1` is disjoint from every EL0 walk descriptor byte at `t2`. -/
theorem el0ReadByte_disj_walkByte_taken {s t1 t2 : State} (hdis : ReadDescDisj s)
    (inv1 : IsaWitness.Std.Cycle.TakenInv s t1) (same1 : ∀ x, cfgAt t1 x = cfgAt s x)
    (inv2 : IsaWitness.Std.Cycle.TakenInv s t2) (same2 : ∀ y, cfgAt t2 y = cfgAt s y)
    {a : Nat} (hr : IsEl0ReadByte t1 a) : ¬ IsWalkByte t2 a :=
  fun hw => el0ReadByte_disj_walkByte hdis (isEl0ReadByte_before inv1 same1 hr)
    (isWalkByte_before inv2 same2 hw)

/-- Across any two intermediate states `t1, t2` of a cycle related to `s` by `TakenInv`, any
EL0 data byte (read or write) at `t1` is disjoint from every EL0 walk descriptor byte at `t2`. -/
theorem el0DataByte_disj_walkByte_taken {s t1 t2 : State} (hdis : ReadDescDisj s)
    (inv1 : IsaWitness.Std.Cycle.TakenInv s t1) (same1 : ∀ x, cfgAt t1 x = cfgAt s x)
    (inv2 : IsaWitness.Std.Cycle.TakenInv s t2) (same2 : ∀ y, cfgAt t2 y = cfgAt s y)
    {a : Nat} (hd : IsEl0DataByte t1 a) : ¬ IsWalkByte t2 a :=
  el0ReadByte_disj_walkByte_taken hdis inv1 same1 inv2 same2 (isEl0ReadByte_of_data hd)

/-! ## Walk writes from `TranslateEquiv` -/

private theorem memAccesses_memWrite_mem {es : List Sail.ConcurrencyInterfaceV1.Event} {pa n : Nat}
    {va : Option Nat} {kd : Access_kind ArmFull.arm_acc_type}
    {v : Option (BitVec (8 * n))} {tag : Option Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag ∈ es) :
    (true, pa, n) ∈ memAccesses es := by
  unfold memAccesses
  rw [List.mem_filterMap]
  exact ⟨Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag, he, rfl⟩

/-- Under `TranslateEquiv`, every `.memWrite` event logged by `AArch64_TranslateAddress` in an
in-scope EL0 state writes only `IsWalkByte s` bytes. -/
theorem translate_memWrite_in_walkByte (hTE : TranslateEquiv)
    {s s' : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {c : Cfg} {ad : AddressDescriptor}
    (hscope : InScope s va acc c)
    (hrun : AArch64_TranslateAddress va acc aligned size s = .ok ad s')
    {pa n : Nat} {va' : Option Nat} {kd : Access_kind ArmFull.arm_acc_type}
    {v : Option (BitVec (8 * n))} {tag : Option Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va' kd v tag ∈
      newEvents s (AArch64_TranslateAddress va acc aligned size s))
    {a : Nat} (hlo : pa ≤ a) (hhi : a < pa + n) : IsWalkByte s a := by
  have hspec := hTE s va acc aligned size c hscope
  rw [hrun] at hspec
  obtain ⟨alt, halt, _, _, _, hacc, _, _, _, _⟩ := hspec
  have he' : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va' kd v tag ∈
      s'.events.toList.drop s.events.size := by
    simpa [newEvents, finSt, hrun] using he
  have hm : (true, pa, n) ∈
      accessesOf (translate c (memOf s) (accessOf acc aligned) va) alt.update := by
    rw [← hacc]
    exact memAccesses_memWrite_mem he'
  unfold accessesOf at hm
  rw [List.mem_append, List.mem_map] at hm
  rcases hm with ⟨_, _, hfalse⟩ | hupd
  · simp at hfalse
  · cases hu : alt.update with
    | none => rw [hu] at hupd; simp at hupd
    | some u =>
      rw [hu] at hupd
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
      rcases hupd with ⟨hfalse, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases hfalse
      · exact isWalkByte_of_leafUpdate hscope.cfg halt hu hlo hhi

/-! ## Log-level classified/walk disjointness and `CoveredTTW` assembly -/

/-- Every byte touched by a classified (`armCls`) event in `log` is EL0-readable in `s`. -/
def ClsTouchesEl0 (s : State) (log : List Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  ∀ x ∈ log, ∀ a, Touches armCls x a → IsEl0ReadByte s a

/-- Every byte touched by a classified (`armCls`) event in `log` is EL0 data-accessible in `s`. -/
def ClsTouchesEl0Data (s : State) (log : List Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  ∀ x ∈ log, ∀ a, Touches armCls x a → IsEl0DataByte s a

theorem clsTouchesEl0_of_data {s : State} {log : List Sail.ConcurrencyInterfaceV1.Event}
    (h : ClsTouchesEl0Data s log) : ClsTouchesEl0 s log :=
  fun x hx a ht => isEl0ReadByte_of_data (h x hx a ht)

/-- Every valued `.AK_ttw` write event in `log` writes only `IsWalkByte s` bytes. -/
def TTWWritesInWalk (s : State) (log : List Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  ∀ e ∈ log, match e with
    | .memWrite pa n _ (.AK_ttw _) (some _) _ => ∀ a, pa ≤ a → a < pa + n → IsWalkByte s a
    | _ => True

/-- Every event in `log` is either `Covered armCls` or a valued `.AK_ttw` descriptor write (`1b`). -/
def OnlyTTWUnclassified (log : List Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  ∀ e ∈ log, Covered armCls e ∨
    ∃ (pa n : Nat) (va : Option Nat) (v : BitVec (8 * n)) (tag : Option Bool),
      e = .memWrite pa n va (.AK_ttw ()) (some v) tag

/-- Core byte-disjointness theorem: under `ReadDescDisj s`, every valued `.AK_ttw` write in
`log` is byte-disjoint from every classified (`armCls`) access in `log`. -/
theorem ttw_write_disj_touches {s : State} {log : List Sail.ConcurrencyInterfaceV1.Event}
    (hdis : ReadDescDisj s) (hcls : ClsTouchesEl0 s log) (httw : TTWWritesInWalk s log)
    {pa n : Nat} {va : Option Nat} {v : BitVec (8 * n)} {tag : Option Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va (.AK_ttw ()) (some v) tag ∈ log) :
    ∀ a, pa ≤ a → a < pa + n → ∀ x ∈ log, ¬ Touches armCls x a := by
  intro a hlo hhi x hx ht
  have hw : IsWalkByte s a := httw _ he a hlo hhi
  have hr : IsEl0ReadByte s a := hcls x hx a ht
  exact el0ReadByte_disj_walkByte hdis hr hw

/-- Assembly with `1b` (`OnlyTTWUnclassified`): discharges `Thread.CoveredTTW armCls log`. -/
theorem coveredTTW_of_walkDisj {s : State} {log : List Sail.ConcurrencyInterfaceV1.Event}
    (hdis : ReadDescDisj s) (h1b : OnlyTTWUnclassified log)
    (hcls : ClsTouchesEl0 s log) (httw : TTWWritesInWalk s log) :
    CoveredTTW armCls log := by
  intro e he
  rcases h1b e he with hcov | ⟨pa, n, va, v, tag, rfl⟩
  · exact Or.inl hcov
  · exact Or.inr (ttw_write_disj_touches hdis hcls httw he)

/-- End-to-end replay faithfulness (`exec_val_ttw`) from `ReadDescDisj`, `1b`, and `1c(ii)`. -/
theorem exec_val_ttw_of_walkDisj {s : State} {log : List Sail.ConcurrencyInterfaceV1.Event}
    (m : Std.ExtHashMap Nat (BitVec 8))
    (hdis : ReadDescDisj s) (h1b : OnlyTTWUnclassified log)
    (hcls : ClsTouchesEl0 s log) (httw : TTWWritesInWalk s log)
    (hrange : ∀ e ∈ log, InRange e) (i : Fin (bytesOfLog armCls log m 0 0).length) :
    evVal (memFn m) (.inl i) = (bytesOfLog armCls log m 0 0)[i].val :=
  exec_val_ttw log m (coveredTTW_of_walkDisj hdis h1b hcls httw) hrange i

end IsaWitness.Std.MemModel.Bridge.WalkDisj
