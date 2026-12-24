/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Export.UserReadFlat
public import IsaWitness.Release.TwoRun.PairReadScopeAF
import IsaWitness.Release.TwoRun.ReadWalkFrame
import IsaWitness.Release.TwoRun.CoreFrame
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsUpd
import IsaWitness.ModelIface.Arch.Export.UserReadPlanView
import IsaWitness.ModelIface.Arch.Export.UserReadRegs
import IsaWitness.ModelIface.Arch.Export.SvebReadPlan
import IsaWitness.ModelIface.Arch.Export.C3
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

/-!
# A planned read keeps the next read ready

The leaf updates of a planned EL0 read set access flags. Bit 10 selects no address,
attribute or permission, so every later translation gives the same address, every
readable byte is unchanged, and a second planned read is still ready. Several bytes of
one access can name the same descriptor; `replay` writes such an update again.
-/

public noncomputable section
open ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak
open IsaWitness.Std.Mem.Store
open IsaWitness.Release.TwoRun.PairReadScopeAF
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
namespace IsaWitness.Release.TwoRun.ReadReadyFrame
set_option autoImplicit false

private theorem noUpdate (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) :
    applyUpdate ee m none = m := rfl

private theorem desc_congr {m m' : PhysMem} (ee : Bool) (a : Nat)
    (h : ∀ j < 8, m (a + j) = m' (a + j)) : readDesc m ee a = readDesc m' ee a := by
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- Writing the access-flag update that `s` selects keeps the step from `s`, even when an
earlier walk already wrote this descriptor. -/
private theorem afStep_replay {ee : Bool} {s t : State} (hst : AFStep ee s t) {a : Nat}
    (ha : a % 8 = 0) : AFStep ee s { t with mem := (applyUpdate ee t.mem
      (leafUpdate a (readDesc (memOf s) ee a) true false)) } := by
  rcases leafUpdate_af_cases a (readDesc (memOf s) ee a) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact hst
  have hit := (after_leaf ee s ha).1
  rw [h] at hit ⊢
  -- The eight bytes written do not depend on the memory below them.
  have same (j : Nat) (hj : j < 8) :=
    (applyUpdate_memOf_hit (ee := ee) (s := t) hj).trans
      (applyUpdate_memOf_hit (ee := ee) (s := s) (u := ⟨a, readDesc (memOf s) ee a,
        readDesc (memOf s) ee a ||| 1#64 <<< 10⟩) hj).symm
  replace hit : readDesc (memOf { t with mem := applyUpdate ee t.mem (some ⟨a,
      readDesc (memOf s) ee a, readDesc (memOf s) ee a ||| 1#64 <<< 10⟩) }) ee a =
        readDesc (memOf s) ee a ||| 1#64 <<< 10 := by
    exact (desc_congr ee a same).trans hit
  refine ⟨hst.1, fun b hb => ?_, fun x hx => isSome_applyUpdate_mono ee _ _ (hst.2.2.1 x hx),
    fun b hb => ?_⟩
  · by_cases hba : b = a
    · subst hba
      rw [hit]
      exact ⟨fun k hk => by rw [testBit_orAF]; simp [hk], fun _ => by rw [testBit_orAF]; simp⟩
    · rw [readDesc_applyUpdate_ne hb ha hba]; exact hst.2.1 b hb
  · by_cases hba : b = a
    · subst hba
      exact .inr fun j hj => (isSome_applyUpdate_iff ee _ _ _).mpr
        (.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩)
    · rw [readDesc_applyUpdate_ne hb ha hba]
      exact (hst.2.2.2 b hb).imp id fun h j hj => isSome_applyUpdate_mono ee _ _ (h j hj)

attribute [local irreducible] applyUpdate readAt?

private abbrev dataRead (al : Bool) : Access := ⟨false, true, false, al⟩

/-! ## The plan's entries -/

private theorem mapM_get {β : Type} (f : Nat → Option β) (d : β) :
    ∀ (xs : List Nat) (l : List β), xs.mapM f = some l →
      l.length = xs.length ∧ ∀ i (h : i < xs.length), f xs[i] = some (l.getD i d)
  | [], l, h => by cases h; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, l, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hs : xs.mapM f with
      | none => simp [hx, hs] at h
      | some ys =>
        simp only [hx, hs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        obtain ⟨len, get⟩ := mapM_get f d xs ys hs
        refine ⟨by simp [len], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hx
        | succ i => simpa using get i (by simpa using hi)

private theorem entry {s : State} {va : BitVec 64} {n : Nat} {plan : List (Nat × Option LeafUpdate)}
    (h : readPlan s va n = some plan) : plan.length = n ∧ ∀ i < n,
      readAt? s (va + BitVec.ofNat 64 i) (isAligned va n) = some (plan.getD i (0, none)) := by
  unfold readPlan at h
  obtain ⟨len, get⟩ := mapM_get
    (fun i => readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)) (0, none) _ _ h
  rw [List.length_range] at len
  refine ⟨len, fun i hi => ?_⟩
  have e := get i (by rw [List.length_range]; exact hi)
  rw [List.getElem_range] at e
  exact e

private theorem mem_entry {n : Nat} {plan : List (Nat × Option LeafUpdate)}
    (len : plan.length = n) {q : Nat × Option LeafUpdate} (h : q ∈ plan) :
    ∃ i < n, plan.getD i (0, none) = q := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact ⟨i, len ▸ hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, e]⟩

private theorem entry_mem {n i : Nat} {plan : List (Nat × Option LeafUpdate)}
    (len : plan.length = n) (hi : i < n) : plan.getD i (0, none) ∈ plan := by
  have h : i < plan.length := len ▸ hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem at_cfg {s : State} {x : BitVec 64} {c : Cfg} {al : Bool}
    (h : cfgAt s x = some c) :
    readAt? s x al = okResult (translate c (memOf s) (dataRead al) x) := by
  unfold readAt?
  rw [h]
  rfl

private theorem okAlt {r : Result} {pa : Nat} {u : Option LeafUpdate}
    (h : okResult r = some (pa, u)) : ∃ alt ∈ r.alts, alt.update = u := by
  unfold okResult at h
  split at h
  · next heq =>
    cases h
    exact ⟨_, by rw [heq]; exact List.mem_singleton_self _, rfl⟩
  · cases h

/-! ## Access flags written by one plan -/

/-- An update that sets AF in one descriptor as `s` reads it. -/
private def Own (s : State) (c : Cfg) (u : Option LeafUpdate) : Prop :=
  u = none ∨ (c.ha = true ∧ ∃ a, a % 8 = 0 ∧
    u = leafUpdate a (readDesc (memOf s) c.ee a) true false)

private theorem own {s : State} {x : BitVec 64} {c : Cfg} {al : Bool} {pa : Nat}
    {u : Option LeafUpdate} (hc : cfgAt s x = some c) (h : readAt? s x al = some (pa, u)) :
    Own s c u := by
  rw [at_cfg hc] at h
  obtain ⟨alt, member, rfl⟩ := okAlt h
  cases hu : alt.update with
  | none => exact .inl rfl
  | some w =>
    obtain ⟨a, al8, ha, e⟩ := translate_read_update_spec c (memOf s) (dataRead al) x rfl member hu
    exact .inr ⟨ha, a, al8, hu.symm.trans e⟩

private theorem mono (ee : Bool) (l : List (Nat × Option LeafUpdate)) {x : Nat} :
    ∀ {m : Std.ExtHashMap Nat (BitVec 8)}, (m.get? x).isSome = true →
      ((l.foldl (fun m q => applyUpdate ee m q.2) m).get? x).isSome = true := by
  induction l with
  | nil => exact id
  | cons q l ih => exact fun h => ih (isSome_applyUpdate_mono ee _ q.2 h)

private theorem fold {s : State} {c : Cfg} (l : List (Nat × Option LeafUpdate))
    (good : ∀ q ∈ l, Own s c q.2) : ∀ {t : State}, AFStep c.ee s t →
      AFStep c.ee s { t with mem := l.foldl (fun m q => applyUpdate c.ee m q.2) t.mem } := by
  induction l with
  | nil => exact fun h => h
  | cons q l ih =>
    intro t st
    rw [List.foldl_cons]
    have next : AFStep c.ee s { t with mem := applyUpdate c.ee t.mem q.2 } := by
      rcases good q List.mem_cons_self with h | ⟨_, a, ha, h⟩
      · rw [h, noUpdate]; exact st
      · rw [h]; exact afStep_replay st ha
    exact ih (fun p hp => good p (List.mem_cons_of_mem _ hp))
      (t := { t with mem := applyUpdate c.ee t.mem q.2 }) next

private theorem fold_off {s : State} {c : Cfg} (l : List (Nat × Option LeafUpdate))
    (good : ∀ q ∈ l, Own s c q.2) (off : c.ha = false) (m : Std.ExtHashMap Nat (BitVec 8)) :
    l.foldl (fun m q => applyUpdate c.ee m q.2) m = m := by
  induction l generalizing m with
  | nil => rfl
  | cons q l ih =>
    rw [List.foldl_cons]
    rcases good q List.mem_cons_self with h | ⟨h, _⟩
    · rw [h, noUpdate]; exact ih (fun p hp => good p (List.mem_cons_of_mem _ hp)) m
    · rw [off] at h; cases h

/-! ## Readiness along the step -/

private theorem reads_al (c : Cfg) (m : PhysMem) (x : BitVec 64) (al : Bool) :
    (translate c m (dataRead al) x).reads = (translate c m (dataRead true) x).reads := by
  cases al with
  | true => rfl
  | false =>
    have range : c.vaOutOfRange (dataRead false) x = c.vaOutOfRange (dataRead true) x := rfl
    unfold translate
    rw [range]
    split
    · rfl
    · dsimp only
      cases c.walkFrom m x 4 c.startLevel c.tableBase0 {} with
      | mk r w => cases w <;> rfl

private theorem access_load {acc : AccessDescriptor} (A : DataLoadAcc acc) :
    accessOf acc true = dataRead true := by
  rcases A.data with h | h <;> simp only [accessOf, h, A.read, A.write] <;> rfl

/-- Both walks give an address, or neither does, at either alignment. -/
private def SamePA (s t : State) : Prop :=
  ∀ x c al, cfgAt s x = some c →
    (okResult (translate c (memOf t) (dataRead al) x)).map Prod.fst =
      (okResult (translate c (memOf s) (dataRead al) x)).map Prod.fst

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
variable [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

/-- A planned read is still ready after access flags were set. -/
private theorem ready {ee : Bool} {s t : State} (st : AFStep ee s t)
    (walk : ∀ x c, cfgAt s x = some c → c.ee = ee) (same : SamePA s t)
    {va : BitVec 64} {acc : AccessDescriptor} {n : Nat} {pair : Bool}
    (h : ReadReady s va acc n pair) : ReadReady t va acc n pair := by
  obtain ⟨C, plan, I, A, M, size, pairSize, scope, planEq, ⟨ram, bound, apart⟩, present, little,
    ordered, wrap, low⟩ := h
  obtain rfl := walk va C I.cfg
  have cfg (x) : cfgAt t x = cfgAt s x := cfgAt_eq_of_regs_eq st.1 x
  have bits := fun a h => (st.2.1 a h).1
  have inside {x : BitVec 64} (h : InScope s x acc C) : InScope t x acc C :=
    hSP.inScope_transport h st.1 (translate_reads_eq10 C _ _ _ x bits) st.2.2.1
  obtain ⟨len, get⟩ := entry planEq
  have next (i : Nat) (hi : i < n) : ∃ u,
      readAt? t (va + BitVec.ofNat 64 i) (isAligned va n) =
        some ((plan.getD i (0, none)).1, u) := by
    have hc := (scope i hi).cfg
    have e := same _ C (isAligned va n) hc
    rw [← at_cfg hc, get i hi, ← at_cfg ((cfg _).trans hc)] at e
    obtain ⟨⟨pa, u⟩, h, hp⟩ := Option.map_eq_some_iff.mp e
    exact ⟨u, by rw [h, ← hp]⟩
  let look := fun i => (readAt? t (va + BitVec.ofNat 64 i) (isAligned va n)).getD (0, none)
  have looked (i : Nat) (hi : i < n) :
      readAt? t (va + BitVec.ofNat 64 i) (isAligned va n) = some (look i) ∧
        (look i).1 = (plan.getD i (0, none)).1 := by
    obtain ⟨u, h⟩ := next i hi
    simp only [look, h, Option.getD_some, and_self]
  have planned : readPlan t va n = some ((List.range n).map look) := by
    have go (xs : List Nat) (b : ∀ i ∈ xs, i < n) :
        xs.mapM (fun i => readAt? t (va + BitVec.ofNat 64 i) (isAligned va n)) =
          some (xs.map look) := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        rw [List.mapM_cons, (looked i (b i List.mem_cons_self)).1,
          ih fun j hj => b j (List.mem_cons_of_mem _ hj)]
        rfl
    exact go _ fun _ h => List.mem_range.mp h
  have getLook (i : Nat) (hi : i < n) : ((List.range n).map look).getD i (0, none) = look i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have back {q : Nat × Option LeafUpdate} (h : q ∈ (List.range n).map look) :
      ∃ p ∈ plan, q.1 = p.1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi := List.mem_range.mp hi
    exact ⟨_, entry_mem len hi, (looked i hi).2⟩
  have endian (u : State) (hu : u.regs = s.regs) :
      runVal (BigEndian acc.acctype) u = some (LdstKit.BigEnd.bigEnd0 s.regs) := by
    have hp : LdstKit.BigEnd.bigEndPre u.regs := by
      rw [hu]; exact ⟨I.execEL0, I.aarch64, I.noA32, I.aa64el0⟩
    unfold runVal
    rw [hBE.bigEndian_run' _ (by rcases A.data with e | e <;> rw [e] <;> rfl) u hp, hu]
  refine ⟨C, (List.range n).map look, inside I, A,
    ⟨by rw [st.1]; exact M.lse2, by rw [st.1]; exact M.noMTE2,
      (hSP.runVal_regs (hSU.alignmentEnforced_det s I.execEL0) st.1).trans M.noAlignCheck⟩,
    size, pairSize, fun i hi => inside (scope i hi), planned, ⟨?_, ?_, ?_⟩, ?_,
    (endian t st.1).trans ((endian s rfl).symm.trans little), ordered, wrap, low⟩
  · intro q hq
    obtain ⟨p, hp, e⟩ := back hq
    rw [e]; exact ram p hp
  · intro q hq
    obtain ⟨p, hp, e⟩ := back hq
    rw [e]; exact bound p hp
  · intro i hi c hc a ha j hj q hq
    obtain ⟨p, hp, e⟩ := back hq
    have hs := (cfg _).symm.trans hc
    obtain rfl := Option.some.inj ((scope i hi).cfg.symm.trans hs)
    rw [translate_reads_eq10 C _ _ _ _ bits] at ha
    rw [e]
    exact apart i hi C hs a ha j hj p hp
  · intro i hi
    rw [getLook i hi, (looked i hi).2]
    have out : ∀ q ∈ plan, UserView.OutsideLeafWrite q.2 (plan.getD i (0, none)).1 := by
      intro q hq U hU j hj e
      obtain ⟨k, hk, rfl⟩ := mem_entry len hq
      have hc := (scope k hk).cfg
      have hg := get k hk
      rw [at_cfg hc, show plan.getD k (0, none) = ((plan.getD k (0, none)).1, some U) by
        rw [← hU]] at hg
      have hr := readUpdate_in_reads C (memOf s) _ _ hg
      rw [reads_al, ← access_load A] at hr
      exact apart k hk C hc U.addr hr j hj _ (entry_mem len hi) e.symm
    have old := present i hi
    rw [Std.ExtHashMap.get?_eq_getElem?, planUpd_get?_outside C.ee plan s.mem (i + 1) _ out,
      ← Std.ExtHashMap.get?_eq_getElem?] at old
    exact mono C.ee _ (st.2.2.1 _ old)

omit hMF hBE hSU hSP in
/-- AF selects no memory attribute, so a Normal leaf stays Normal. -/
private theorem normal {s t : State} (cfg : ∀ x, cfgAt t x = cfgAt s x)
    (on : ∀ x c, cfgAt s x = some c → c.ha = true ∧ ∀ a, a % 8 = 0 →
      Bits10 (readDesc (memOf t) c.ee a).toNat (readDesc (memOf s) c.ee a).toNat)
    {x : BitVec 64} (h : NormalLeaf s x) : NormalLeaf t x := by
  intro c hc l a d p leaf
  have hs := (cfg x).symm.trans hc
  obtain ⟨ha, bits⟩ := on x c hs
  unfold translate at leaf
  split at leaf
  · cases leaf
  rename_i open_
  dsimp only at leaf
  cases ht : c.walkFrom (memOf t) x 4 c.startLevel c.tableBase0 {} with
  | mk r w =>
    rw [ht] at leaf
    cases w with
    | error e => cases leaf
    | ok q =>
      obtain ⟨l', a', d', p'⟩ := q
      cases leaf
      have al := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsUpd.walkFrom_leaf_aligned
        c (memOf t) x 4 _ _ {} l a d p (tableBase0_mod8 c) (by rw [ht])
      have now := walkFrom_ok_eq10 c (memOf t) (memOf t) x ha (fun _ _ _ _ => rfl) 4 _ _ {} l a d p
        (tableBase0_mod8 c) (by rw [ht])
      have was := walkFrom_ok_eq10 c (memOf s) (memOf t) x ha bits 4 _ _ {} l a d p
        (tableBase0_mod8 c) (by rw [ht])
      rw [ht] at now
      cases now
      have old : (translate c (memOf s) ⟨false, true, false, true⟩ x).leaf =
          some (l, a, readDesc (memOf s) c.ee a, p) := by
        unfold translate
        rw [ite_eq_right open_]
        cases hw : c.walkFrom (memOf s) x 4 c.startLevel c.tableBase0 {} with
        | mk r w =>
          rw [hw] at was
          dsimp only at was
          subst was
          rfl
      rw [attrs_eq10 c _ (bits a al)]
      exact h c hs l a _ p old

omit hMF hBE hSU hSP in
private theorem samePA_on {s t : State} (on : ∀ x c, cfgAt s x = some c → c.ha = true ∧
    ∀ a, a % 8 = 0 →
      Bits10 (readDesc (memOf t) c.ee a).toNat (readDesc (memOf s) c.ee a).toNat) :
    SamePA s t :=
  fun x c al hc => ReadWalkFrame.readPA c (memOf s) (memOf t) x al (on x c hc).1 (on x c hc).2

omit hMF hBE hSU hSP in
private theorem disjoint_same {s t : State} (cfg : ∀ x, cfgAt t x = cfgAt s x)
    (mem : memOf t = memOf s) (h : ReadDescDisjoint s) : ReadDescDisjoint t := by
  intro x y c pa hc hp a ha i hi
  have hp' : el0ReadPA? s x = some pa := by simpa only [el0ReadPA?, cfg, mem] using hp
  rw [mem] at ha
  exact h x y c pa ((cfg y).symm.trans hc) hp' a ha i hi

/-- **A second planned read is ready after the first.** Hardware may set access flags
during the first read. The registers, the separation from descriptors, Normal memory types and all
readable bytes are unchanged.
The two spans are unrelated: they may be unaligned, overlap or cross pages. -/
theorem after_read {s t : State} {va vb : BitVec 64} {n m : Nat} {acc acc' : AccessDescriptor}
    {pair pair' : Bool} {v : BitVec (n * 8)}
    (first : ReadReady s va acc n pair) (second : ReadReady s vb acc' m pair')
    (dis : ReadDescDisjoint s)
    (run : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t)) :
    ReadReady t vb acc' m pair' ∧ t.regs = s.regs ∧ ReadDescDisjoint t ∧
      (∀ x, NormalLeaf s x → NormalLeaf t x) ∧
      ∀ x, el0ReadByte? t x = el0ReadByte? s x := by
  obtain ⟨C, plan, I, A, M, size, pairSize, scope, planEq, planOk, present, little, ordered, _, _⟩ :=
    first
  obtain ⟨v', t', hP, hR, -, -, -, -, mem, -⟩ := SvebM1b.readCallPlan s va acc n pair C plan I A M
    size pairSize scope planEq planOk present little ordered
  obtain rfl : t = t' := by
    rcases run with h | ⟨hp, h⟩
    · have e := h.symm.trans hP
      cases e
      rfl
    · have e := h.symm.trans (hR hp)
      cases e
      rfl
  have regs := readCallPlan_regs I A M size pairSize scope planEq planOk present little ordered hP
  have cfg (x) : cfgAt t x = cfgAt s x := cfgAt_eq_of_regs_eq regs x
  obtain ⟨len, get⟩ := entry planEq
  have good : ∀ q ∈ plan, Own s C q.2 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := mem_entry len hq
    exact own (scope i hi).cfg (get i hi)
  have folded : t.mem = plan.foldl (fun m q => applyUpdate C.ee m q.2) s.mem := by
    rw [mem]
    unfold planUpd
    rw [List.take_of_length_le (Nat.le_of_eq len)]
  have step : AFStep C.ee s t := by
    have h := fold plan good (afStep_refl C.ee s)
    unfold AFStep memOf at h ⊢
    rw [regs, folded]
    exact h
  have shared (x c) (hc : cfgAt s x = some c) : c.ee = C.ee ∧ c.ha = C.ha := by
    have h := IsaWitness.Export.C3.cfgAtSharedWalkControls s x va c C hc I.cfg
    exact ⟨h.2.1, h.2.2.1⟩
  cases ha : C.ha with
  | false =>
    have same : t.mem = s.mem := folded.trans (fold_off plan good ha s.mem)
    have view : memOf t = memOf s := by unfold memOf; rw [same]
    exact ⟨ready step (fun x c h => (shared x c h).1) (fun x c al _ => by rw [view]) second, regs,
      disjoint_same cfg view dis, fun x h => (normalLeaf_congr cfg same x).mpr h,
      el0ReadByte?_congr cfg same⟩
  | true =>
    have on (x c) (hc : cfgAt s x = some c) : c.ha = true ∧ ∀ a, a % 8 = 0 →
        Bits10 (readDesc (memOf t) c.ee a).toNat (readDesc (memOf s) c.ee a).toNat := by
      obtain ⟨ee, h⟩ := shared x c hc
      exact ⟨h.trans ha, fun a al => ee ▸ (step.2.1 a al).1⟩
    have away (x pa) (hp : el0ReadPA? s x = some pa) : t.mem.get? pa = s.mem.get? pa := by
      rw [mem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
      refine planUpd_get?_outside C.ee plan s.mem n pa ?_
      intro q hq U hU j hj e
      obtain ⟨k, hk, rfl⟩ := mem_entry len hq
      have hc := (scope k hk).cfg
      have hg := get k hk
      rw [at_cfg hc, show plan.getD k (0, none) = ((plan.getD k (0, none)).1, some U) by
        rw [← hU]] at hg
      have hr := readUpdate_in_reads C (memOf s) _ _ hg
      rw [reads_al] at hr
      exact dis x _ C pa hc hp U.addr hr j hj e.symm
    obtain ⟨sep, bytes⟩ := ReadWalkFrame.preserve dis I.cfg cfg ha (on va C I.cfg).2 away
    exact ⟨ready step (fun x c h => (shared x c h).1) (samePA_on on) second, regs, sep,
      fun x => normal cfg on, bytes⟩

end IsaWitness.Release.TwoRun.ReadReadyFrame
end
