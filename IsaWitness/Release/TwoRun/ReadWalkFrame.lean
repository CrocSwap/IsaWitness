/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsUpd
public import IsaWitness.Release.Instruction.ReadWalks
public import IsaWitness.Cycle.Export.UserReadMap
import IsaWitness.Release.Instruction.Atomic.ReadBytePA
public import IsaWitness.Release.TwoRun.PairReadScopeAFDefs
import IsaWitness.Release.TwoRun.PairReadScopeAF
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.C3
import IsaWitness.Release.TwoRun.MemReadProof
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts

public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Release.Instruction IsaWitness.Release.TwoRun.PairReadScopeAF
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.ModelIface.Arch
namespace IsaWitness.Release.TwoRun.ReadWalkFrame
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem singlePA (r : Result) {pa : Nat} {attrs : Attrs} {g p : Bool}
    {up : Option LeafUpdate} (h : r.alts = [⟨.ok pa attrs g p, up⟩]) :
    (okResult r).map Prod.fst = some pa := by
  unfold okResult
  rw [h]
  rfl

/-- When hardware sets AF, toggling descriptor bit 10 leaves the read address
unchanged. Compare the walks both ways so failure is preserved as well. -/
theorem readPA (c : Cfg) (m n : PhysMem) (x : BitVec 64) (al : Bool) (ha : c.ha = true)
    (bits : ∀ a, a % 8 = 0 → Bits10 (readDesc n c.ee a).toNat (readDesc m c.ee a).toNat) :
    (okResult (translate c n ⟨false, true, false, al⟩ x)).map Prod.fst =
      (okResult (translate c m ⟨false, true, false, al⟩ x)).map Prod.fst := by
  unfold translate
  split
  · rfl
  dsimp only
  generalize hn : c.walkFrom n x 4 c.startLevel c.tableBase0 {} = rn
  generalize hm : c.walkFrom m x 4 c.startLevel c.tableBase0 {} = rm
  obtain ⟨_, wn⟩ := rn
  obtain ⟨_, wm⟩ := rm
  cases wn with
  | error e =>
    cases wm with
    | error f => cases e; cases f; rfl
    | ok leaf =>
      obtain ⟨l, a, d, p⟩ := leaf
      have h := walkFrom_ok_eq10 c n m x ha (fun a h k hk => (bits a h k hk).symm)
        4 _ _ {} l a d p (tableBase0_mod8 c) (by rw [hm])
      rw [hn] at h
      cases h
  | ok leaf =>
    obtain ⟨l, a, d, p⟩ := leaf
    have aligned := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsUpd.walkFrom_leaf_aligned c n x 4 _ _ {} l a d p (tableBase0_mod8 c) (by rw [hn])
    have he := walkFrom_ok_eq10 c m n x ha bits 4 _ _ {} l a d p
      (tableBase0_mod8 c) (by rw [hn])
    have hd := walkFrom_ok_eq10 c n n x ha (fun _ _ _ _ => rfl) 4 _ _ {} l a d p
      (tableBase0_mod8 c) (by rw [hn])
    rw [hm] at he
    rw [hn] at hd
    dsimp only at he hd
    cases hd
    subst wm
    have b := bits a aligned
    dsimp only
    rw [el0Perms_eq10 c p b, outputAddr_eq10 c l x b, attrs_eq10 c _ b]
    simp only [Bool.not_false, Bool.and_false, Bool.false_and,
      Bool.true_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, ha]
    cases ((c.attrs ⟨false, true, false, al⟩ (readDesc m c.ee a).toNat).device && !al)
    case true =>
      cases (readDesc n c.ee a).toNat.testBit 10 <;>
        cases (readDesc m c.ee a).toNat.testBit 10 <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases perm : (c.el0Perms p (readDesc m c.ee a).toNat).r
    · cases hn10 : (readDesc n c.ee a).toNat.testBit 10 <;>
        cases hm10 : (readDesc m c.ee a).toNat.testBit 10 <;> rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (singlePA _ rfl).trans (singlePA _ rfl).symm

private theorem topMod {a b : Nat} (ha : 0 < a) (hb : 0 < b) (d : a ∣ b) :
    (b - 1) % a = a - 1 := by
  have e : ((b - 1) % a + 1) % a = 0 := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hb, Nat.mod_eq_zero_of_dvd d]
  have lt := Nat.mod_lt (b - 1) ha
  apply Classical.byContradiction
  intro ne
  rw [Nat.mod_eq_of_lt (by omega : (b - 1) % a + 1 < a)] at e
  omega

/-- A fetch may check the top byte even when a data read ignores it. Any
in-range walk is therefore also in range for the corresponding data read. -/
private theorem readRange {c : Cfg} {acc : Access} {va : BitVec 64}
    (h : c.vaOutOfRange acc va = false) : c.vaOutOfRange readAccess va = false := by
  have le : c.addrTop readAccess ≤ c.addrTop acc := by
    unfold Cfg.addrTop readAccess
    cases ht : c.tbid <;> cases hf : acc.fetch <;> cases hi : c.tbi <;> decide
  unfold Cfg.vaOutOfRange at h ⊢
  dsimp only at h ⊢
  split
  · rfl
  rename_i notlt
  rw [ite_eq_right (by omega : ¬ c.addrTop acc < c.iaBits)] at h
  have dvd := Nat.pow_dvd_pow 2 (show c.addrTop readAccess + 1 - c.iaBits ≤
      c.addrTop acc + 1 - c.iaBits by omega)
  have eq := Nat.mod_mod_of_dvd (va.toNat >>> c.iaBits) dvd
  unfold field at h ⊢
  cases sign : upperHalf va <;>
    simp only [sign, Bool.false_eq_true, ↓reduceIte, bne_eq_false_iff_eq] at h ⊢
  · rw [← eq, h, Nat.zero_mod]
  · rw [← eq, h, topMod (Nat.two_pow_pos _) (Nat.two_pow_pos _) dvd]

private theorem readSeen {c : Cfg} {m : PhysMem} {acc : Access} {x : BitVec 64} {a : Nat}
    (h : a ∈ (translate c m acc x).reads) :
    a ∈ (translate c m readAccess x).reads := by
  unfold translate at h ⊢
  split at h
  · simp at h
  rename_i ok
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at ok
  have r := readRange ok.1.2
  simp only [ok.1.1, r, ok.2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases hw : c.walkFrom m x 4 c.startLevel c.tableBase0 {} with
  | mk rs w =>
    rw [hw] at h
    cases w <;> exact h

private theorem readByte (s : State) (dis : ReadDescDisjoint s) (x : BitVec 64) :
    el0ReadByte? s x = (el0ReadPA? s x).bind (fun pa =>
      if isMMIO pa then none else s.mem.get? pa) := by
  cases hc : cfgAt s x with
  | none => simp [el0ReadPA?, el0ReadByte?, hc]
  | some c =>
    cases ho : okResult (translate c (memOf s) readAccess x) with
    | none =>
      unfold readAccess at ho
      simp [el0ReadPA?, el0ReadByte?, hc, ho]
    | some v =>
      obtain ⟨pa, up⟩ := v
      unfold readAccess at ho
      have hp : el0ReadPA? s x = some pa := by simp [el0ReadPA?, hc, ho]
      cases h : isMMIO pa with
      | false => simpa [hp, h] using Atomic.el0ReadByte_of_pa dis hp h
      | true => simp [hp, el0ReadByte?, hc, ho, need, h]

/-- AF changes at one set of walk controls keep descriptor separation and every byte view, if
hardware updates are on and no byte that EL0 can read has changed in memory. -/
theorem preserve {s t : State} {v : BitVec 64} {c : Cfg}
    (sep : ReadDescDisjoint s) (cfg : cfgAt s v = some c)
    (ctrl : ∀ x, cfgAt t x = cfgAt s x) (ha : c.ha = true)
    (bits : ∀ a, a % 8 = 0 →
      Bits10 (readDesc (memOf t) c.ee a).toNat (readDesc (memOf s) c.ee a).toNat)
    (away : ∀ x pa, el0ReadPA? s x = some pa → t.mem.get? pa = s.mem.get? pa) :
    ReadDescDisjoint t ∧ ∀ x, el0ReadByte? t x = el0ReadByte? s x := by
  have paEq (x) : el0ReadPA? t x = el0ReadPA? s x := by
    unfold el0ReadPA?
    rw [ctrl]
    cases hc : cfgAt s x with
    | none => simp
    | some d =>
      obtain ⟨_, ee, on, _⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s v x c d cfg hc
      have e := readPA d (memOf s) (memOf t) x true (on ▸ ha) (ee ▸ bits)
      have proj (o : Option (Nat × Option LeafUpdate)) :
          (o.bind fun p => (pure p.1 : Option Nat)) = o.map Prod.fst := by cases o <;> rfl
      simpa only [Option.bind_eq_bind, Option.bind_some, proj] using e
  have dis : ReadDescDisjoint t := by
    intro x y d pa hc hp a h i hi
    rw [ctrl] at hc
    rw [paEq] at hp
    obtain ⟨_, ee, _⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s v y c d cfg hc
    rw [translate_reads_eq10 d (memOf s) (memOf t) _ y (ee ▸ bits)] at h
    exact sep x y d pa hc hp a h i hi
  refine ⟨dis, fun x => ?_⟩
  rw [readByte t dis, readByte s sep, paEq]
  cases hp : el0ReadPA? s x with
  | none => rfl
  | some pa => simp only [Option.bind, away x pa hp]

/-- An alternative either leaves memory alone or sets AF in one descriptor.
The latter case requires HA, and the descriptor lies outside every readable PA. -/
private theorem one {s : State} {v : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (sep : ReadDescDisjoint s) (cfg : cfgAt s v = some c) (read : acc.write = false)
    (member : alt ∈ (translate c (memOf s) acc v).alts) :
    let t := { s with mem := applyUpdate c.ee s.mem alt.update }
    ReadDescDisjoint t ∧ ∀ x, el0ReadByte? t x = el0ReadByte? s x := by
  cases h : alt.update with
  | none => exact ⟨sep, fun _ => rfl⟩
  | some u =>
    obtain ⟨a, al, ha, leaf⟩ := translate_read_update_spec c (memOf s) acc v read member h
    have upd := leaf.symm.trans h
    refine preserve sep cfg
      (cfgAt_eq_of_regs_eq rfl) ha ?_ ?_
    · rw [← upd]
      exact fun b hb => ((afStep_self_leaf c.ee s al).2.1 b hb).1
    · intro x pa hp
      refine S3Straddle.Facts.applyUpdate_get?_outside (hMF := inferInstance)
        c.ee s.mem (some u) pa ?_
      intro w hw i hi he
      obtain ⟨_, rd, _⟩ := S3Straddle.Facts.walkUpdateIsFlags (hMF := inferInstance)
        _ _ _ _ _ w member (h.trans hw)
      exact sep x v c pa cfg hp w.addr (readSeen rd) i hi he.symm

/-- Keep descriptor disjointness for subsequent lanes, including after a fault update. -/
theorem chain {s : State} {m : Std.ExtHashMap Nat (BitVec 8)}
    (dis : ReadDescDisjoint s) (walks : ReadWalks s m) :
    ReadDescDisjoint { s with mem := m } ∧
      ∀ x, el0ReadByte? { s with mem := m } x = el0ReadByte? s x := by
  induction walks with
  | start => exact ⟨dis, fun _ => rfl⟩
  | @step m va c acc alt prior cfg read member ih =>
    have hcfg : cfgAt { s with mem := m } va = some c :=
      (cfgAt_eq_of_regs_eq (s := s) (t := { s with mem := m }) rfl va).trans cfg
    obtain ⟨dis', eq⟩ := one ih.1 hcfg read member
    exact ⟨dis', fun x => (eq x).trans (ih.2 x)⟩

end IsaWitness.Release.TwoRun.ReadWalkFrame
end
