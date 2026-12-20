/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.OriginHelpers

@[expose] public noncomputable section
/-!
# D2731: Same-page `IsEl0DataByte` and `OkWritePage` transport

If an EL0 data translation `translate c (memOf u) ac va` has an `.ok pa ...` alternative, then
for every byte offset `i` within the same 4 KiB page (`va.toNat % 4096 + i < 4096`), assuming
`12 ≤ c.iaBits` and `12 ≤ c.oaBits`:
* `isEl0DataByte_same_page`: `IsEl0DataByte u (pa + i)` (hence `IsEl0ReadByte u (pa + i)`), and
* `okWritePage_same_page`: when `ac.write = true`, `OkWritePage u (pa + i)`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj
set_option autoImplicit false

private theorem granuleBits_ge_12'' (g : TGx) : 12 ≤ granuleBits g := by
  cases g <;> decide

private theorem same_page_testBit {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) {k : Nat} (hk : 12 ≤ k) :
    (BitVec.ofNat 64 (va.toNat + i)).toNat.testBit k = va.toNat.testBit k := by
  have hlt : va.toNat + i < 2 ^ 64 := by
    have hv := va.isLt
    have : 2 ^ 64 = 4096 * 2 ^ 52 := by decide
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdiv : (va.toNat + i) / 4096 = va.toNat / 4096 := by omega
  have hsh : (va.toNat + i) >>> 12 = va.toNat >>> 12 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact hdiv
  have htb := congrArg (fun n => n.testBit (k - 12)) hsh
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, show 12 + (k - 12) = k by omega] at htb
  exact htb

private theorem same_page_field {va : BitVec 64} {i hi lo : Nat}
    (hpage : va.toNat % 4096 + i < 4096) (hlo : 12 ≤ lo) :
    field (BitVec.ofNat 64 (va.toNat + i)).toNat hi lo = field va.toNat hi lo := by
  unfold field
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hj : j < hi + 1 - lo
  · simp only [hj, decide_true, Bool.true_and]
    exact same_page_testBit hpage (by omega)
  · simp [hj]

private theorem same_page_descAddr (c : Cfg) (level base : Nat) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) :
    c.descAddr level base (BitVec.ofNat 64 (va.toNat + i)) = c.descAddr level base va := by
  unfold Cfg.descAddr
  have hg : 12 ≤ granuleBits c.tgx := granuleBits_ge_12'' c.tgx
  dsimp only
  rw [same_page_field hpage (by omega)]

theorem outputAddr_mod4096 (c : Cfg) (level base d : Nat) (va : BitVec 64) :
    c.outputAddr level base d va % 4096 = va.toNat % 4096 := by
  unfold Cfg.outputAddr
  dsimp only
  generalize hmsb_def : granuleBits c.tgx + stride c.tgx * (3 - level) +
    (if c.contiguous level d = true then contiguousLog c.tgx level else 0) = msb
  have hmsb : 12 ≤ msb := by
    have hg : 12 ≤ granuleBits c.tgx := granuleBits_ge_12'' c.tgx; omega
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow (j := 12), Nat.testBit_mod_two_pow (j := 12)]
  by_cases hk : k < 12
  · simp only [hk, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      show ¬(msb ≤ k) by omega, decide_false, Bool.false_and, Bool.false_or,
      Nat.testBit_mod_two_pow, show k < msb by omega]
  · simp [hk]

private theorem same_page_outputAddr (c : Cfg) (level base d : Nat) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) :
    c.outputAddr level base d (BitVec.ofNat 64 (va.toNat + i)) =
      c.outputAddr level base d va + i := by
  unfold Cfg.outputAddr
  dsimp only
  generalize hmsb_def : granuleBits c.tgx + stride c.tgx * (3 - level) +
    (if c.contiguous level d = true then contiguousLog c.tgx level else 0) = msb
  have hmsb : 12 ≤ msb := by
    have hg : 12 ≤ granuleBits c.tgx := granuleBits_ge_12'' c.tgx
    omega
  have hlt : va.toNat + i < 2 ^ 64 := by
    have hv := va.isLt
    have : 2 ^ 64 = 4096 * 2 ^ 52 := by decide
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdvd : 4096 ∣ 2 ^ msb := by
    change 2 ^ 12 ∣ 2 ^ msb
    exact Nat.pow_dvd_pow 2 hmsb
  have hmod : (va.toNat + i) % 2 ^ msb = va.toNat % 2 ^ msb + i := by
    obtain ⟨q, hq⟩ := hdvd
    have hqpos : 0 < q := by
      have : 0 < 2 ^ msb := Nat.two_pow_pos msb
      omega
    have hmodmul : ∀ n : Nat, n % (4096 * q) = 4096 * ((n / 4096) % q) + n % 4096 := by
      intro n
      have h1 := Nat.div_add_mod n (4096 * q)
      have h2 := Nat.div_add_mod n 4096
      have h3 := Nat.div_add_mod (n / 4096) q
      rw [Nat.div_div_eq_div_mul] at h3
      have hlt : 4096 * ((n / 4096) % q) + n % 4096 < 4096 * q := by
        have ha : (n / 4096) % q < q := Nat.mod_lt _ hqpos
        have hb : n % 4096 < 4096 := Nat.mod_lt _ (by decide)
        have : 4096 * ((n / 4096) % q + 1) ≤ 4096 * q := Nat.mul_le_mul_left 4096 ha
        omega
      have heq : n = (4096 * q) * (n / (4096 * q)) + (4096 * ((n / 4096) % q) + n % 4096) := by
        have : 4096 * (n / 4096) = 4096 * (q * (n / (4096 * q)) + (n / 4096) % q) := congrArg (4096 * ·) h3.symm
        rw [Nat.mul_add, ← Nat.mul_assoc] at this
        omega
      omega
    have h1 := hmodmul va.toNat
    have h2 := hmodmul (va.toNat + i)
    rw [hq, h1, h2]
    have hd : (va.toNat + i) / 4096 = va.toNat / 4096 := by omega
    have hm : (va.toNat + i) % 4096 = va.toNat % 4096 + i := by omega
    rw [hd, hm]; omega
  rw [hmod]
  have hor_add : ∀ (hi lo : Nat), lo < 2 ^ msb → (hi <<< msb) ||| lo = (hi <<< msb) + lo := by
    intro hi lo hlo
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < msb
    · have hadd : ((hi <<< msb) + lo).testBit k = lo.testBit k := by
        rw [Nat.shiftLeft_eq]
        have : (hi * 2 ^ msb + lo) % 2 ^ msb = lo := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
        have htb := congrArg (fun n => n.testBit k) this
        rw [Nat.testBit_mod_two_pow] at htb
        simpa [hk] using htb
      simp [show ¬(msb ≤ k) by omega, hadd]
    · have hlo0 : lo.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))
      have hadd : ((hi <<< msb) + lo).testBit k = hi.testBit (k - msb) := by
        rw [Nat.shiftLeft_eq]
        have : (hi * 2 ^ msb + lo) / 2 ^ msb = hi := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos msb), Nat.div_eq_of_lt hlo, Nat.add_zero]
        have htb := congrArg (fun n => n.testBit (k - msb)) this
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
            show msb + (k - msb) = k by omega] at htb
        exact htb
      simp [show msb ≤ k by omega, hlo0, hadd]
  have hlo1 : va.toNat % 2 ^ msb < 2 ^ msb := Nat.mod_lt _ (Nat.two_pow_pos msb)
  have hlo2 : va.toNat % 2 ^ msb + i < 2 ^ msb := by
    rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos msb)
  rw [hor_add _ _ hlo2, hor_add _ _ hlo1]
  omega

private theorem same_page_oaOutOfRange (c : Cfg) (level base d : Nat) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) (hoa : 12 ≤ c.oaBits) :
    c.oaOutOfRange (c.outputAddr level base d (BitVec.ofNat 64 (va.toNat + i))) =
    c.oaOutOfRange (c.outputAddr level base d va) := by
  rw [same_page_outputAddr c level base d hpage]
  unfold Cfg.oaOutOfRange
  have hmod := outputAddr_mod4096 c level base d va
  have hdiv : (c.outputAddr level base d va + i) / 2 ^ c.oaBits =
      c.outputAddr level base d va / 2 ^ c.oaBits := by
    have hdvd : 4096 ∣ 2 ^ c.oaBits := by
      change 2 ^ 12 ∣ 2 ^ c.oaBits; exact Nat.pow_dvd_pow 2 hoa
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]

private theorem same_page_walkFrom (c : Cfg) (m : PhysMem) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) (hoa : 12 ≤ c.oaBits) :
    ∀ (fuel level base : Nat) (t : TablePerms),
      c.walkFrom m (BitVec.ofNat 64 (va.toNat + i)) fuel level base t =
      c.walkFrom m va fuel level base t
  | 0, _, _, _ => rfl
  | fuel + 1, level, base, t => by
    unfold Cfg.walkFrom
    dsimp only
    rw [same_page_descAddr c level base hpage]
    split
    · rfl
    · split
      · rfl
      · split
        · rw [same_page_walkFrom c m hpage hoa fuel (level + 1) _ _]
        · split
          · rw [same_page_oaOutOfRange c level _ _ hpage hoa]
          · rfl

private theorem same_page_vaOutOfRange (c : Cfg) (ac : Access) {va : BitVec 64} {i : Nat}
    (hpage : va.toNat % 4096 + i < 4096) (hia : 12 ≤ c.iaBits) :
    c.vaOutOfRange ac (BitVec.ofNat 64 (va.toNat + i)) = c.vaOutOfRange ac va := by
  unfold Cfg.vaOutOfRange upperHalf
  have h55 : (BitVec.ofNat 64 (va.toNat + i)).getLsbD 55 = va.getLsbD 55 := by
    change (BitVec.ofNat 64 (va.toNat + i)).toNat.testBit 55 = va.toNat.testBit 55
    exact same_page_testBit hpage (by omega)
  dsimp only
  split
  · rfl
  · rw [h55, same_page_field hpage hia]

/-- Same-page `IsEl0DataByte`: if `translate c (memOf u) ac va` has an `.ok pa ...` alternative
with `ac.fetch = false` and `(ac.read ∨ ac.write)`, then for any byte offset `i` within the same
4 KiB page (`va.toNat % 4096 + i < 4096`), `IsEl0DataByte u (pa + i)`. -/
theorem isEl0DataByte_same_page {u : State} {va : BitVec 64} {c : Cfg} {ac : Access} {alt : Alt}
    {pa : Nat} {at_ : Attrs} {ng gp : Bool} {i : Nat}
    (hc' : cfgAt u (BitVec.ofNat 64 (va.toNat + i)) = some c)
    (hf : ac.fetch = false) (hrw : ac.read = true ∨ ac.write = true)
    (halt : alt ∈ (translate c (memOf u) ac va).alts)
    (hok : alt.outcome = .ok pa at_ ng gp)
    (hpage : va.toNat % 4096 + i < 4096)
    (hia : 12 ≤ c.iaBits) (hoa : 12 ≤ c.oaBits) :
    IsEl0DataByte u (pa + i) := by
  let va' := BitVec.ofNat 64 (va.toNat + i)
  unfold translate at halt
  split at halt
  · simp only [List.mem_singleton] at halt; rw [halt] at hok; cases hok
  · rename_i hcond
    generalize hw : c.walkFrom (memOf u) va 4 c.startLevel c.tableBase0 {} = w at halt
    rcases w with ⟨reads, res⟩
    cases res with
    | error _ => simp only [List.mem_singleton] at halt; rw [halt] at hok; cases hok
    | ok leaf =>
      rcases leaf with ⟨level, a, d, t⟩
      dsimp only at halt
      have hpa : pa = c.outputAddr level (c.leafBase level d.toNat) d.toNat va := by
        split at halt
        · simp only [List.mem_flatMap, List.mem_map] at halt
          obtain ⟨_, _, _, _, rfl⟩ := halt; cases hok
        · split at halt
          · rw [List.mem_append, List.mem_singleton] at halt
            rcases halt with h1 | h2
            · simp only [List.mem_flatMap, List.mem_map] at h1
              obtain ⟨_, _, _, _, rfl⟩ := h1; cases hok
            · rw [h2] at hok; cases hok; rfl
          · by_cases hp : (if ac.fetch = true then !(c.el0Perms t d.toNat).x
                else ac.read && !(c.el0Perms t d.toNat).r || ac.write && !(c.el0Perms t d.toNat).w) = true
            · simp only [hp, ↓reduceIte, List.mem_flatMap, List.mem_map] at halt
              obtain ⟨_, _, _, _, rfl⟩ := halt; cases hok
            · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at halt
              rw [halt] at hok; cases hok; rfl
      have hnot_align : ¬(!ac.fetch && (c.attrs ac d.toNat).device && !ac.aligned) = true := by
        intro h1; simp only [h1, ↓reduceIte] at halt
        simp only [List.mem_flatMap, List.mem_map] at halt
        obtain ⟨_, _, _, _, rfl⟩ := halt; cases hok
      have hnot_perm : ¬(if ac.fetch = true then !(c.el0Perms t d.toNat).x
          else ac.read && !(c.el0Perms t d.toNat).r || ac.write && !(c.el0Perms t d.toNat).w) = true := by
        intro h1
        have hdev : (ac.fetch && (c.attrs ac d.toNat).device && (c.el0Perms t d.toNat).x) = false := by simp [hf]
        simp only [hnot_align, hdev, h1, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at halt
        obtain ⟨_, _, _, _, rfl⟩ := halt; cases hok
      let alt' : Alt := {
        outcome := Outcome.ok (c.outputAddr level (c.leafBase level d.toNat) d.toNat va')
          (c.attrs ac d.toNat) (d.toNat.testBit 11) (d.toNat.testBit 50),
        update := leafUpdate a d c.ha (c.dbmWritable d.toNat && ac.write) }
      refine ⟨va', c, ac, alt', c.attrs ac d.toNat, d.toNat.testBit 11, d.toNat.testBit 50,
        hc', hf, hrw, ?_, ?_⟩
      · unfold translate
        have hcond' : (c.epd || c.vaOutOfRange ac va' || c.e0pd) = false := by
          rw [same_page_vaOutOfRange c ac hpage hia]; exact Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte]
        rw [same_page_walkFrom c (memOf u) hpage hoa, hw]
        dsimp only
        have hna : (!ac.fetch && (c.attrs ac d.toNat).device && !ac.aligned) = false := Bool.eq_false_iff.mpr hnot_align
        have hdev : (ac.fetch && (c.attrs ac d.toNat).device && (c.el0Perms t d.toNat).x) = false := by simp [hf]
        have hnp : (if ac.fetch = true then !(c.el0Perms t d.toNat).x else ac.read && !(c.el0Perms t d.toNat).r || ac.write && !(c.el0Perms t d.toNat).w) = false := Bool.eq_false_iff.mpr hnot_perm
        simp only [hna, hdev, hnp, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_singleton_self _
      · dsimp only [alt']
        rw [same_page_outputAddr c level _ _ hpage, ← hpa]

/-- Same-page `OkWritePage`: if `translate c (memOf u) ac va` has an `.ok pa ...` alternative with
`ac.write = true`, then for any byte offset `i` within the same 4 KiB page, `OkWritePage u (pa + i)`. -/
theorem okWritePage_same_page {u : State} {va : BitVec 64} {c : Cfg} {ac : Access} {alt : Alt}
    {pa : Nat} {at_ : Attrs} {ng gp : Bool} {i : Nat}
    (hc : cfgAt u va = some c) (hw : ac.write = true)
    (halt : alt ∈ (translate c (memOf u) ac va).alts)
    (hok : alt.outcome = .ok pa at_ ng gp)
    (hpage : va.toNat % 4096 + i < 4096) :
    OkWritePage u (pa + i) := by
  have hmod : pa % 4096 = va.toNat % 4096 := by
    unfold translate at halt
    split at halt
    · simp only [List.mem_singleton] at halt; rw [halt] at hok; cases hok
    · generalize c.walkFrom (memOf u) va 4 c.startLevel c.tableBase0 {} = w at halt
      rcases w with ⟨reads, res⟩
      cases res with
      | error _ => simp only [List.mem_singleton] at halt; rw [halt] at hok; cases hok
      | ok leaf =>
        rcases leaf with ⟨level, a, d, t⟩
        dsimp only at halt
        have hpa : pa = c.outputAddr level (c.leafBase level d.toNat) d.toNat va := by
          split at halt
          · simp only [List.mem_flatMap, List.mem_map] at halt
            obtain ⟨_, _, _, _, rfl⟩ := halt; cases hok
          · split at halt
            · rw [List.mem_append, List.mem_singleton] at halt
              rcases halt with h1 | h2
              · simp only [List.mem_flatMap, List.mem_map] at h1
                obtain ⟨_, _, _, _, rfl⟩ := h1; cases hok
              · rw [h2] at hok; cases hok; rfl
            · by_cases hp : (if ac.fetch = true then !(c.el0Perms t d.toNat).x
                  else ac.read && !(c.el0Perms t d.toNat).r || ac.write && !(c.el0Perms t d.toNat).w) = true
              · simp only [hp, ↓reduceIte, List.mem_flatMap, List.mem_map] at halt
                obtain ⟨_, _, _, _, rfl⟩ := halt; cases hok
              · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at halt
                rw [halt] at hok; cases hok; rfl
        rw [hpa]
        exact outputAddr_mod4096 c level (c.leafBase level d.toNat) d.toNat va
  refine ⟨va, c, ac, hc, hw, alt, halt, pa, at_, ng, gp, hok, ?_⟩
  omega

theorem ok_pa_mod4096 {c : Cfg} {m : PhysMem} {ac : Access} {va : BitVec 64}
    {alt : Alt} {pa : Nat} {at_ : Attrs} {ng gp : Bool}
    (halt : alt ∈ (translate c m ac va).alts) (hok : alt.outcome = .ok pa at_ ng gp) :
    pa % 4096 = va.toNat % 4096 := by
  unfold translate at halt
  split at halt
  · simp only [List.mem_singleton] at halt; rw [halt] at hok; cases hok
  · generalize hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = w at halt
    rcases w with ⟨reads, res⟩
    cases res with
    | error _ => simp only [List.mem_singleton] at halt; rw [halt] at hok; cases hok
    | ok leaf =>
      rcases leaf with ⟨lv, a, d, tp⟩
      dsimp only at halt
      have hflt : ∀ k : FaultKind, ∀ alt' ∈
          (if c.ha && !d.toNat.testBit 10 then [false, true] else [false]).flatMap (fun af =>
            (if k == .alignment && (c.dbmWritable d.toNat && ac.write) then [false, true] else [false]).map fun db =>
              Alt.mk (.fault k lv) (leafUpdate a d af db)),
          alt'.outcome ≠ .ok pa at_ ng gp := by
        intro k alt' hmem
        simp only [List.mem_flatMap, List.mem_map] at hmem
        rcases hmem with ⟨af, _, db, _, rfl⟩
        intro h; cases h
      split at halt
      · exact absurd hok (hflt .alignment alt halt)
      · split at halt
        · rcases List.mem_append.mp halt with hf | hokm
          · exact absurd hok (hflt .permission alt hf)
          · rcases List.mem_singleton.mp hokm with rfl
            cases hok
            exact outputAddr_mod4096 c lv (c.leafBase lv d.toNat) d.toNat va
        · split at halt <;>
          · split at halt
            · exact absurd hok (hflt .permission alt halt)
            · rcases List.mem_singleton.mp halt with rfl
              cases hok
              exact outputAddr_mod4096 c lv (c.leafBase lv d.toNat) d.toNat va

end IsaWitness.Std.MemModel.Bridge.WalkDisj
