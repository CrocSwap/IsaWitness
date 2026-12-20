/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.UserMemFetch

@[expose] public noncomputable section

/-!
# D2697 1c(ii)(a): Stage-1 EL0-writable implies EL0-readable (PIE/POE disabled)

Both at the `IsaWitness.Std.Translate` spec level (`Cfg.el0Perms`, `translate`, `el0Write?`,
`el0WritePA?`) and directly on the Sail model (`AArch64_S1DirectBasePermissions`,
`AArch64_S1ComputePermissions`): with PIE (`wp.pie = 0#1`) and EL0 POE disabled, every
EL0-writable stage-1 leaf is also EL0-readable (AP[2:1] and APTable encodings).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj
set_option autoImplicit false

/-! ## Spec-level permission and walk-read lemmas -/

/-- Under direct stage-1 EL0 permissions, writable implies readable. -/
theorem el0Perms_r_of_w (c : Cfg) (t : TablePerms) (d : Nat)
    (hw : (c.el0Perms t d).w = true) : (c.el0Perms t d).r = true := by
  unfold Cfg.el0Perms at hw ⊢
  dsimp only at hw ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hw ⊢
  exact ⟨Or.inl hw.1, by simp [hw.2]⟩

private theorem field_eq_zero_of_wider {n a b c : Nat} (hbc : b ≤ c)
    (h : field n c a = 0) : field n b a = 0 := by
  unfold field at h ⊢
  have hdiv : 2 ^ (b + 1 - a) ∣ 2 ^ (c + 1 - a) := Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv (Nat.dvd_of_mod_eq_zero h))

private theorem field_eq_ones_of_wider {n a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h : field n c a = 2 ^ (c + 1 - a) - 1) : field n b a = 2 ^ (b + 1 - a) - 1 := by
  unfold field at h ⊢
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 (show b + 1 - a ≤ c + 1 - a by omega)
  have hm_pos : 0 < 2 ^ (b + 1 - a) := Nat.pow_pos (by omega)
  cases k with
  | zero =>
    have := Nat.pow_pos (a := 2) (n := c + 1 - a) (by omega)
    omega
  | succ k' =>
    have hmod : ((n >>> a) % 2 ^ (c + 1 - a)) % 2 ^ (b + 1 - a) = (n >>> a) % 2 ^ (b + 1 - a) := by
      rw [hk, Nat.mod_mul_right_mod]
    rw [h] at hmod
    have hsub : 2 ^ (c + 1 - a) - 1 = (2 ^ (b + 1 - a) - 1) + 2 ^ (b + 1 - a) * k' := by
      rw [hk, Nat.mul_succ]; omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
    exact hmod.symm

/-- Any access whose VA is in range is also in range for a data read (instruction fetch with
`TBID=1` checks a wider top range `[63:iaBits]` than data `[55:iaBits]`). -/
theorem vaOutOfRange_data_of_any (c : Cfg) (ac : Access) (va : BitVec 64)
    (h : c.vaOutOfRange ac va = false) :
    c.vaOutOfRange { fetch := false, read := true, write := false, aligned := true } va = false := by
  unfold Cfg.vaOutOfRange Cfg.addrTop at h ⊢
  dsimp only at h ⊢
  cases htbi : c.tbi <;> cases htbid : c.tbid <;> cases hfetch : ac.fetch <;>
    simp only [htbi, htbid, hfetch, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ite_true, ite_false] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · by_cases h55 : 55 < c.iaBits
    · simp [h55]
    · have h63 : ¬ 63 < c.iaBits := by omega
      simp only [h55, h63, ite_false] at h ⊢
      have hle : c.iaBits ≤ 55 := by omega
      cases huh : upperHalf va <;>
        simp only [huh, Bool.false_eq_true, ite_true, ite_false, bne_eq_false_iff_eq] at h ⊢
      · exact field_eq_zero_of_wider (by omega) h
      · exact field_eq_ones_of_wider hle (by omega) h

/-- Every descriptor address read by `translate c m ac va` is also read by the EL0 data-read
translation of `va`. -/
theorem reads_subset_read (c : Cfg) (m : PhysMem) (ac : Access) (va : BitVec 64) {d : Nat}
    (hd : d ∈ (translate c m ac va).reads) :
    d ∈ (translate c m { fetch := false, read := true, write := false, aligned := true } va).reads := by
  unfold translate at hd ⊢
  split at hd
  · simp at hd
  · rename_i hno
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hno
    have hvr := vaOutOfRange_data_of_any c ac va hno.1.2
    have hno' : ¬ (c.epd || c.vaOutOfRange { fetch := false, read := true, write := false, aligned := true } va || c.e0pd) = true := by
      simp [hno.1.1, hvr, hno.2]
    simp only [hno']
    generalize hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = w at hd ⊢
    rcases w with ⟨reads, res⟩
    cases res <;> exact hd

/-- If `Cfg.walkFrom` reaches a leaf at descriptor address `a`, then `a` is in its `reads` list. -/
theorem walkFrom_leaf_mem_reads (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ fuel level base t reads lv a d tp,
      c.walkFrom m va fuel level base t = (reads, .ok (lv, a, d, tp)) → a ∈ reads
  | 0, _, _, _, _, _, _, _, _, h => by simp [Cfg.walkFrom] at h
  | fuel + 1, level, base, t, reads, lv, a, d, tp, h => by
    unfold Cfg.walkFrom at h
    dsimp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · rename_i _ _ _
          generalize hw : c.walkFrom m va fuel (level + 1)
            (c.nextTable (readDesc m c.ee (c.descAddr level base va)).toNat)
            (if c.hpd then t else t.add (readDesc m c.ee (c.descAddr level base va)).toNat) = r at h
          rcases r with ⟨rs, res⟩
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact List.mem_cons_of_mem _ (walkFrom_leaf_mem_reads c m va fuel _ _ _ rs lv a d tp hw)
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · split at h
                · simp at h
                · split at h
                  · simp at h
                  · simp only [Prod.mk.injEq, Except.ok.injEq] at h
                    obtain ⟨rfl, _, rfl, _, _⟩ := h
                    exact List.mem_cons_self ..
          · simp at h

private theorem leafUpdate_addr {a : Nat} {d : BitVec 64} {af db : Bool} {u : LeafUpdate}
    (h : leafUpdate a d af db = some u) : u.addr = a := by
  unfold leafUpdate at h
  dsimp only at h
  by_cases hne : ((if db then (if af then d ||| 1#64 <<< 10 else d) &&& ~~~(1#64 <<< 7)
      else (if af then d ||| 1#64 <<< 10 else d)) != d) = true
  · rw [ite_eq_left hne] at h
    simp only [Option.some.injEq] at h
    rw [← h]
  · rw [ite_eq_right hne] at h
    cases h

private theorem mem_faultAlts {a : Nat} {d : BitVec 64} {k : FaultKind} {level : Nat}
    {afWould dbWould : Bool} {alt : Alt}
    (h : alt ∈ (if afWould then [false, true] else [false]).flatMap fun af =>
      (if (k == .alignment && dbWould) then [false, true] else [false]).map fun db =>
        { outcome := Outcome.fault k level, update := leafUpdate a d af db : Alt }) :
    alt.outcome = .fault k level ∧ ∀ u, alt.update = some u → u.addr = a := by
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨af, _, db, _, rfl⟩ := h
  exact ⟨rfl, fun _ hu => leafUpdate_addr hu⟩

/-- Any leaf update produced by `translate c m ac va` targets a descriptor address in the
data-read walk's `reads` list. -/
theorem update_addr_mem_reads (c : Cfg) (m : PhysMem) (ac : Access) (va : BitVec 64)
    {alt : Alt} {u : LeafUpdate}
    (halt : alt ∈ (translate c m ac va).alts) (hu : alt.update = some u) :
    u.addr ∈ (translate c m { fetch := false, read := true, write := false, aligned := true } va).reads := by
  have hmem : u.addr ∈ (translate c m ac va).reads := by
    unfold translate at halt ⊢
    split at halt
    · simp only [List.mem_singleton] at halt
      rw [halt] at hu; cases hu
    · rename_i hno
      simp only [hno]
      generalize hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = w at halt ⊢
      rcases w with ⟨reads, res⟩
      cases res with
      | error e =>
        simp only [List.mem_singleton] at halt
        rw [halt] at hu; cases hu
      | ok leaf =>
        rcases leaf with ⟨lv, a, d, tp⟩
        have ha : a ∈ reads := walkFrom_leaf_mem_reads c m va 4 c.startLevel c.tableBase0 {} reads lv a d tp hw
        dsimp only at halt
        have haddr : u.addr = a := by
          split at halt
          · exact (mem_faultAlts halt).2 u hu
          · split at halt
            · simp only [List.mem_append, List.mem_singleton] at halt
              rcases halt with hf | rfl
              · exact (mem_faultAlts hf).2 u hu
              · exact leafUpdate_addr hu
            · by_cases hpf : (if ac.fetch then !(c.el0Perms tp d.toNat).x
                  else (ac.read && !(c.el0Perms tp d.toNat).r) || (ac.write && !(c.el0Perms tp d.toNat).w)) = true
              · rw [ite_eq_left hpf] at halt
                exact (mem_faultAlts halt).2 u hu
              · rw [ite_eq_right hpf] at halt
                simp only [List.mem_singleton] at halt
                rw [halt] at hu
                exact leafUpdate_addr hu
        rw [haddr]; exact ha
  exact reads_subset_read c m ac va hmem

/-- If any EL0 stage-1 data access (read, write, or RMW; aligned or unaligned) succeeds with
physical address `pa`, then an aligned EL0 data read of the same `va` succeeds with the same `pa`. -/
theorem translate_read_of_data_ok (c : Cfg) (m : PhysMem) (ac : Access) (va : BitVec 64)
    (hf : ac.fetch = false) (hrw : ac.read = true ∨ ac.write = true)
    {alt : Alt} {pa : Nat} {at_ : Attrs} {ng gp : Bool}
    (halt : alt ∈ (translate c m ac va).alts) (hok : alt.outcome = .ok pa at_ ng gp) :
    ∃ u', okResult (translate c m { fetch := false, read := true, write := false, aligned := true } va) =
      some (pa, u') := by
  unfold translate at halt ⊢
  split at halt
  · simp only [List.mem_singleton] at halt
    rw [halt] at hok; cases hok
  · rename_i hno
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hno
    have hvr := vaOutOfRange_data_of_any c ac va hno.1.2
    have hno' : ¬ (c.epd || c.vaOutOfRange { fetch := false, read := true, write := false, aligned := true } va || c.e0pd) = true := by
      simp [hno.1.1, hvr, hno.2]
    simp only [hno']
    generalize hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = w at halt ⊢
    rcases w with ⟨reads, res⟩
    cases res with
    | error e =>
      simp only [List.mem_singleton] at halt
      rw [halt] at hok; cases hok
    | ok leaf =>
      rcases leaf with ⟨lv, a, d, tp⟩
      dsimp only at halt ⊢
      have hinstr : (ac.fetch && (c.attrs ac d.toNat).device && (c.el0Perms tp d.toNat).x) = false := by
        simp [hf]
      split at halt
      · have := (mem_faultAlts halt).1
        rw [this] at hok; cases hok
      · rw [hinstr] at halt
        simp only [hf, Bool.false_eq_true, ite_false] at halt
        split at halt
        · have := (mem_faultAlts halt).1
          rw [this] at hok; cases hok
        · rename_i hnp
          simp only [List.mem_singleton] at halt
          rw [halt] at hok
          simp only [Outcome.ok.injEq] at hok
          obtain ⟨hpa, _, _, _⟩ := hok
          have hpr : (c.el0Perms tp d.toNat).r = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true,
              Bool.not_eq_true', not_or, not_and] at hnp
            rcases hrw with hr | hw_
            · cases h : (c.el0Perms tp d.toNat).r
              · exact absurd h (hnp.1 hr)
              · rfl
            · apply el0Perms_r_of_w
              cases h : (c.el0Perms tp d.toNat).w
              · exact absurd h (hnp.2 hw_)
              · rfl
          refine ⟨leafUpdate a d c.ha false, ?_⟩
          simp [okResult, hpr, hpa]

/-- Any successful EL0 stage-1 data translation reaches an EL0-readable physical address. -/
theorem el0ReadPA_of_data_ok (s : State) (va : BitVec 64) (c : Cfg) (ac : Access)
    (hc : cfgAt s va = some c) (hf : ac.fetch = false) (hrw : ac.read = true ∨ ac.write = true)
    {alt : Alt} {pa : Nat} {at_ : Attrs} {ng gp : Bool}
    (halt : alt ∈ (translate c (memOf s) ac va).alts) (hok : alt.outcome = .ok pa at_ ng gp) :
    el0ReadPA? s va = some pa := by
  obtain ⟨u', hu'⟩ := translate_read_of_data_ok c (memOf s) ac va hf hrw halt hok
  simp only [el0ReadPA?, Bind.bind, Option.bind, hc, hu']
  rfl

/-- An EL0-writable virtual address is EL0-readable at the same physical address. -/
theorem el0ReadPA_of_el0Write (s : State) (va : BitVec 64) {pa : Nat} {u : Option LeafUpdate}
    (h : el0Write? s va = some (pa, u)) : el0ReadPA? s va = some pa := by
  unfold el0Write? at h
  generalize hc : cfgAt s va = oc at h
  cases oc with
  | none => cases h
  | some c =>
    simp only [Bind.bind, Option.bind] at h
    unfold okResult at h
    generalize ha : (translate c (memOf s) { fetch := false, read := false, write := true, aligned := true } va).alts = alts at h
    cases alts with
    | nil => cases h
    | cons a1 rest =>
      cases rest with
      | cons _ _ => simp at h
      | nil =>
        rcases a1 with ⟨out, upd⟩
        cases out with
        | fault _ _ => cases h
        | ok p at_ ng gp =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact el0ReadPA_of_data_ok s va c _ hc rfl (Or.inr rfl) (alt := { outcome := .ok p at_ ng gp, update := upd }) (by rw [ha]; simp) rfl

/-- `el0WritePA? s va = some pa → el0ReadPA? s va = some pa`. -/
theorem el0ReadPA_of_el0WritePA (s : State) (va : BitVec 64) {pa : Nat}
    (h : IsaWitness.Std.Leak.el0WritePA? s va = some pa) : el0ReadPA? s va = some pa := by
  unfold IsaWitness.Std.Leak.el0WritePA? at h
  generalize hw : el0Write? s va = ow at h
  cases ow with
  | none => cases h
  | some p =>
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact el0ReadPA_of_el0Write s va hw

/-! ## Sail-level stage-1 permission lemma -/

private theorem twoBitCases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  revert x; decide

private theorem bind_ok_inv {α β : Type} {m : SailM α} {f : α → SailM β} {s s' : State} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a t, m s = .ok a t ∧ f a t = .ok b s' := by
  simp only [Bind.bind, EStateM.bind] at h
  cases hm : m s with
  | error e t => rw [hm] at h; cases h
  | ok a t => rw [hm] at h; exact ⟨a, t, rfl, h⟩

/-- Directly on Sail `AArch64_S1DirectBasePermissions`: at EL0 in an unprivileged regime,
a writable output implies a readable output (`out.w = 1#1 → out.r = 1#1`). -/
theorem s1DirectBasePermissions_el0_r_of_w
    (regime : Regime) (ws : TTWState) (wp : S1TTWParams) (acc : AccessDescriptor)
    (unp : HasUnprivileged regime = true) (el0 : acc.el = EL0)
    (s s' : State) (out : S1AccessControls)
    (hrun : AArch64_S1DirectBasePermissions regime ws wp acc s = .ok out s') :
    out.w = 1#1 → out.r = 1#1 := by
  unfold AArch64_S1DirectBasePermissions at hrun
  obtain ⟨_, t1, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t2, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t3, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t4, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t5, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t6, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t7, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t8, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t9, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t10, _, hrun⟩ := bind_ok_inv hrun
  simp only [unp, ite_true] at hrun
  obtain ⟨tup, t11, htup, hrun⟩ := bind_ok_inv hrun
  have h1 : tup.2.2.2.2.1 = 1#1 → tup.2.2.2.1 = 1#1 := by
    obtain ⟨_, t12, _, htup⟩ := bind_ok_inv htup
    obtain ⟨_, t13, _, htup⟩ := bind_ok_inv htup
    simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at htup
    obtain ⟨rfl, _⟩ := htup
    have hwidth : BitVec.setWidth 2 (Sail.BitVec.extractLsb ws.permissions.ap 2 1) =
        Sail.BitVec.extractLsb ws.permissions.ap 2 1 := rfl
    rw [hwidth]
    rcases twoBitCases (Sail.BitVec.extractLsb ws.permissions.ap 2 1) with hap | hap | hap | hap <;>
      rcases twoBitCases ws.permissions.ap_table with hapt | hapt | hapt | hapt <;>
      simp [hap, hapt]
  have he0 : (acc.el == EL0) = true := by rw [el0]; rfl
  simp only [he0, ite_true, pure, EStateM.pure, EStateM.Result.ok.injEq] at hrun
  obtain ⟨rfl, _⟩ := hrun
  exact h1

/-- Directly on Sail `AArch64_S1ComputePermissions`: at EL0 in an unprivileged regime with
PIE disabled (`wp.pie = 0#1`) and EL0 POE disabled (`AArch64_S1E0POEnabled` returns `false`),
a writable output implies a readable output (`out.w = 1#1 → out.r = 1#1`), and `out.overlay = false`. -/
theorem s1ComputePermissions_el0_r_of_w
    (regime : Regime) (ws : TTWState) (wp : S1TTWParams) (acc : AccessDescriptor)
    (unp : HasUnprivileged regime = true) (el0 : acc.el = EL0) (hpie : wp.pie = 0#1)
    (s s' : State) (out : S1AccessControls)
    (hpoe : ∀ t b t', AArch64_S1E0POEnabled regime wp.nv1 t = .ok b t' → b = false)
    (hrun : AArch64_S1ComputePermissions regime ws wp acc s = .ok out s') :
    (out.w = 1#1 → out.r = 1#1) ∧ out.overlay = false := by
  unfold AArch64_S1ComputePermissions at hrun
  obtain ⟨_, t1, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨_, t2, _, hrun⟩ := bind_ok_inv hrun
  have hpie' : (wp.pie == 1#1) = false := by rw [hpie]; rfl
  simp only [hpie'] at hrun
  obtain ⟨p1, t3, hp1, hrun⟩ := bind_ok_inv hrun
  have hdir := s1DirectBasePermissions_el0_r_of_w regime ws wp acc unp el0 t2 t3 p1 hp1
  have he0 : (acc.el == EL0) = true := by rw [el0]; rfl
  simp only [he0, ite_true] at hrun
  obtain ⟨w3, t4, hw3, hrun⟩ := bind_ok_inv hrun
  obtain ⟨w2, t5, hw2, hw3'⟩ := bind_ok_inv hw3
  have hw2f : w2 = false := hpoe t3 w2 t5 hw2
  subst hw2f
  simp only [Bool.not_false, pure, EStateM.pure, EStateM.Result.ok.injEq] at hw3'
  obtain ⟨rfl, _⟩ := hw3'
  simp only [ite_true] at hrun
  obtain ⟨p2, t6, hp2, hrun⟩ := bind_ok_inv hrun
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at hp2
  obtain ⟨rfl, _⟩ := hp2
  simp only [Bool.false_eq_true, ite_false] at hrun
  obtain ⟨p3, t7, hp3, hrun⟩ := bind_ok_inv hrun
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at hp3
  obtain ⟨rfl, _⟩ := hp3
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure, EStateM.pure,
    EStateM.Result.ok.injEq] at hrun
  obtain ⟨rfl, _⟩ := hrun
  by_cases hwxn : (p1.wxn == 1#1) = true
  · simp [hwxn]; exact hdir
  · simp [hwxn]; exact hdir

end IsaWitness.Std.MemModel.Bridge.WalkDisj
