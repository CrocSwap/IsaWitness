/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.UserView.Interface.Abi

/-!
# `Release.Export.CodeFetchView`: code bytes in the view give the fetched word (D4)

Where the four bytes at `pc` are EL0-readable with values `b0 … b3` and EL0-executable (the fetch
translation succeeds), the EL0 instruction fetch returns the little-endian word of those bytes.
The fetch and the data read share the walk, its output address and its leaf update
(`okResult_fetch_read`), so the fetched byte is the read byte.

* D4a `fetchWord_of_code`: `CodeAtPC s pc b0 b1 b2 b3 → fetchWord? s pc = some (codeWord …)`;
* D4b `hfw_of_code`: under `FetchScopeF s`, every successful `__FetchInstr s.regs._PC` returns that
  word (the card's fetch hypothesis `hfw`).

"Executable at EL0" is the model's own fetch view `(el0FetchPA? s x).isSome`: no new premise.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

private theorem okResult_some' {r : Result} {p : Nat} {u : Option LeafUpdate}
    (h : okResult r = some (p, u)) :
    ∃ (at' : Attrs) (nG gp : Bool),
      r.alts = [{ outcome := .ok p at' nG gp, update := u }] := by
  unfold okResult at h
  rcases hr : r.alts with _ | ⟨⟨o, u'⟩, _ | ⟨y, l⟩⟩
  · simp [hr] at h
  · cases o with
    | ok pa at' nG gp =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨at', nG, gp, rfl⟩
    | fault k l => simp [hr] at h
  · simp [hr] at h

/-- The EL0 fetch and data read of `va` reach the same output address with the same leaf update
(a copy of `Cycle.Proof.L6.L3A.okResult_fetch_read`). -/
private theorem okResult_fetch_read' (c : Cfg) (m : PhysMem) (va : BitVec 64)
    {p₁ p₂ : Nat} {u₁ u₂ : Option LeafUpdate}
    (h₁ : okResult (translate c m ⟨true, false, false, true⟩ va) = some (p₁, u₁))
    (h₂ : okResult (translate c m ⟨false, true, false, true⟩ va) = some (p₂, u₂)) :
    p₁ = p₂ ∧ u₁ = u₂ := by
  obtain ⟨a₁, n₁, g₁, e₁⟩ := okResult_some' h₁
  obtain ⟨a₂, n₂, g₂, e₂⟩ := okResult_some' h₂
  unfold translate at e₁ e₂
  split at e₁
  · simp at e₁
  split at e₂
  · simp at e₂
  rcases hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with
      ⟨reads, _ | ⟨level, a, d, t⟩⟩ <;> simp only [hw] at e₁ e₂
  · simp at e₁
  · cases hx : (c.el0Perms t d.toNat).x <;> cases hr : (c.el0Perms t d.toNat).r <;>
      cases hdev : (c.attrs ⟨true, false, false, true⟩ d.toNat).device <;>
      cases hha : c.ha <;> cases hb : d.toNat.testBit 10 <;> simp_all

/-- An EL0-readable, EL0-executable byte is the byte the EL0 fetch returns. -/
theorem fetchByte_of_read {s : State} {x : BitVec 64} {b : BitVec 8}
    (hr : el0ReadByte? s x = some b) (hx : (el0FetchPA? s x).isSome) :
    el0FetchByte? s x = some b := by
  unfold el0ReadByte? at hr
  unfold el0FetchPA? at hx
  unfold el0FetchByte?
  rcases hc : cfgAt s x with _ | c
  · simp [hc] at hr
  rcases h2 : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with _ | ⟨p₂, u₂⟩
  · simp [hc, h2] at hr
  rcases h1 : okResult (translate c (memOf s) ⟨true, false, false, true⟩ x) with _ | ⟨p₁, u₁⟩
  · simp [hc, h1] at hx
  obtain ⟨rfl, rfl⟩ := okResult_fetch_read' c (memOf s) x h1 h2
  simp only [hc, h2, Option.bind_eq_bind, Option.bind_some] at hr
  simpa only [hc, fetchAccess, h1, Option.bind_eq_bind, Option.bind_some] using hr

/-- The little-endian instruction word of four code bytes (as `fetchWord?` assembles it). -/
def codeWord (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  (BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0).cast (of_decide_eq_true rfl)

/-- The four bytes at `pc` are EL0-readable with values `b0 … b3` and EL0-executable. -/
def CodeAtPC (s : State) (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8) : Prop :=
  el0ReadByte? s pc = some b0 ∧ el0ReadByte? s (pc + 1) = some b1 ∧
    el0ReadByte? s (pc + 2) = some b2 ∧ el0ReadByte? s (pc + 3) = some b3 ∧
    (el0FetchPA? s pc).isSome ∧ (el0FetchPA? s (pc + 1)).isSome ∧
    (el0FetchPA? s (pc + 2)).isSome ∧ (el0FetchPA? s (pc + 3)).isSome

/-- **D4a.** Code bytes in the view give the EL0 fetch word. -/
theorem fetchWord_of_code {s : State} {pc : BitVec 64} {b0 b1 b2 b3 : BitVec 8}
    (h : CodeAtPC s pc b0 b1 b2 b3) : fetchWord? s pc = some (codeWord b0 b1 b2 b3) := by
  obtain ⟨r0, r1, r2, r3, x0, x1, x2, x3⟩ := h
  simp only [fetchWord?, fetchByte_of_read r0 x0, fetchByte_of_read r1 x1,
    fetchByte_of_read r2 x2, fetchByte_of_read r3 x3, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- **D4b.** Under the fetch scope, every successful A64 fetch at the PC returns the word of the
code bytes there (the card's `hfw`). -/
theorem hfw_of_code [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts] {s : State}
    {b0 b1 b2 b3 : BitVec 8} (hsc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF s)
    (h : CodeAtPC s s.regs._PC b0 b1 b2 b3) :
    ∀ w' sF, (ArmFull.Functions.__FetchInstr s.regs._PC) s = .ok (.__A64, w') sF →
      w' = codeWord b0 b1 b2 b3 := by
  obtain ⟨t, ht⟩ := hF.s4_fetchInstr_mapped s hsc _ (fetchWord_of_code h)
  intro w' sF hw
  rw [ht] at hw
  cases hw
  rfl


/-! ## D4c: from the ABI view's `CodeAt` to the fetch word

Stated for any `Abi.View` whose `mem` is the EL0 read view and whose `exec` is the EL0 fetch view
(`Release.Export.SvebAbiView.abiView` is one: `abiView_mem`, `abiView_exec`, both `rfl`). -/

open IsaWitness.Std.UserView.Abi in
private theorem addr_succ (p : VA) (k j : Nat) : addr p (k + j) = addr p k + BitVec.ofNat 64 j := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

open IsaWitness.Std.UserView.Abi in
/-- **D4c.** Four consecutive code bytes of `img` (from byte `k`) give `CodeAtPC` at their
address. -/
theorem codeAtPC_of_codeAt {s : State} {v : View}
    (hmem : ∀ va, v.mem va = el0ReadByte? s va)
    (hexec : ∀ va, v.exec va = (el0FetchPA? s va).isSome)
    {base : VA} {img : Image} (hc : CodeAt v base img) {k : Nat}
    (hk : k + 3 < img.code.length) :
    CodeAtPC s (addr (img.start base) k) (img.code[k]'(by omega)) (img.code[k + 1]'(by omega))
      (img.code[k + 2]'(by omega)) (img.code[k + 3]) := by
  obtain ⟨_, hb⟩ := hc
  have at' : ∀ j (hj : k + j < img.code.length),
      el0ReadByte? s (addr (img.start base) k + BitVec.ofNat 64 j) = some (img.code[k + j]) ∧
        (el0FetchPA? s (addr (img.start base) k + BitVec.ofNat 64 j)).isSome := by
    intro j hj
    obtain ⟨h1, h2⟩ := hb (k + j) hj
    rw [addr_succ] at h1 h2
    exact ⟨(hmem _).symm.trans h1, (hexec _).symm.trans h2⟩
  have a0 := at' 0 (by omega)
  have a1 := at' 1 (by omega)
  have a2 := at' 2 (by omega)
  have a3 := at' 3 hk
  simp only [Nat.add_zero, BitVec.add_zero] at a0 a1 a2 a3
  exact ⟨a0.1, a1.1, a2.1, a3.1, a0.2, a1.2, a2.2, a3.2⟩

open IsaWitness.Std.UserView.Abi in
/-- **D4c, card form.** At a PC inside the image's code, every successful A64 fetch returns the
word of the four code bytes there. `k` is any index with `k + 3 < len`: the PC's alignment comes
from `FetchScopeF` (PC mod 4 = 0), not from `CodeAt`; at a misaligned PC the fetch faults and no
card claim applies. -/
theorem hfw_of_codeAt [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts] {s : State} {v : View}
    (hmem : ∀ va, v.mem va = el0ReadByte? s va)
    (hexec : ∀ va, v.exec va = (el0FetchPA? s va).isSome)
    (hsc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF s)
    {base : VA} {img : Image} (hc : CodeAt v base img) {k : Nat}
    (hk : k + 3 < img.code.length) (hpc : s.regs._PC = addr (img.start base) k) :
    ∀ w' sF, (ArmFull.Functions.__FetchInstr s.regs._PC) s = .ok (.__A64, w') sF →
      w' = codeWord (img.code[k]'(by omega)) (img.code[k + 1]'(by omega))
        (img.code[k + 2]'(by omega)) (img.code[k + 3]) :=
  hfw_of_code hsc (hpc ▸ codeAtPC_of_codeAt hmem hexec hc hk)

end IsaWitness.Release.Export.CodeFetchView
