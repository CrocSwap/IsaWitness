/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Fetch.V22
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpDet

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

-- CORE: an aligned instruction word is wholly inside one translation granule.
open Sail ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

/-- The state selects the same walk configuration for all addresses in a VA range. -/
theorem cfgAt_sameVARange (s : State) (va vb : BitVec 64)
    (range : va.getLsbD 55 = vb.getLsbD 55) : cfgAt s va = cfgAt s vb := by
  have hv : AArch64_GetVARange va = AArch64_GetVARange vb := by
    unfold AArch64_GetVARange
    rw [access55, access55, range]
  have wp (r : Regime) : AArch64_GetS1TTWParams r .SS_NonSecure va =
      AArch64_GetS1TTWParams r .SS_NonSecure vb := by
    unfold AArch64_GetS1TTWParams
    rw [hv]
  have epd (r : Regime) : AArch64_S1EPD r va = AArch64_S1EPD r vb := by
    unfold AArch64_S1EPD
    rw [hv]
  have ttbr (r : Regime) : AArch64_S1TTBR r va = AArch64_S1TTBR r vb := by
    unfold AArch64_S1TTBR
    rw [hv]
  unfold cfgAt
  simp only [range, wp, epd, ttbr]

private theorem alignedBlock (n i bits : Nat) (aligned : n % 4 = 0) (small : i < 4) (width : 2 ≤
    bits) :
    (n + i) >>> bits = n >>> bits := by
  have exponents : bits = 2 + (bits - 2) := by omega
  have radix : 2 ^ bits = 4 * 2 ^ (bits - 2) := by
    calc
      2 ^ bits = 2 ^ (2 + (bits - 2)) := congrArg (fun k => 2 ^ k) exponents
      _ = 4 * 2 ^ (bits - 2) := Nat.pow_add _ _ _
  have quarter : (n + i) / 4 = n / 4 := by omega
  simp only [Nat.shiftRight_eq_div_pow, radix, ← Nat.div_div_eq_div_mul, quarter]

private theorem fetchLane_toNat (va : BitVec 64) (aligned : va.toNat % 4 = 0) (i : Nat) (hi : i < 4)
    :
    (va + BitVec.ofNat 64 i).toNat = va.toNat + i := by
  have total := va.isLt
  have inside : va.toNat + i < 2 ^ 64 := by simp only [Nat.reducePow] at *; omega
  have off : i < 2 ^ 64 := by simp only [Nat.reducePow]; omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt off, Nat.mod_eq_of_lt inside]

private theorem fetchLane_cfg (s : State) (va : BitVec 64) (aligned : va.toNat % 4 = 0)
    (i : Nat) (hi : i < 4) : cfgAt s (va + BitVec.ofNat 64 i) = cfgAt s va := by
  apply cfgAt_sameVARange
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, fetchLane_toNat va aligned i hi]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, alignedBlock _ _ _ aligned hi (by
      decide)]

theorem okResult_singleton (r : Result) (pa : Nat) (u : Option LeafUpdate)
    (ok : okResult r = some (pa, u)) :
    ∃ attrs nG gp, r.alts = [{ outcome := .ok pa attrs nG gp, update := u }] := by
  unfold okResult at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨_, _, _, h⟩
  · cases ok

omit hMF in
private def pageAlt (bits : Nat) (alt : Alt) : Alt :=
  match alt.outcome with
  | .ok pa attrs nG gp => { alt with outcome := .ok (pa >>> bits) attrs nG gp }
  | _ => alt

private theorem pageAlt_singleton (bits : Nat) (alts : List Alt) (pa : Nat) (attrs : Attrs)
    (nG gp : Bool) (u : Option LeafUpdate)
    (same : alts.map (pageAlt bits) = [{ outcome := .ok (pa >>> bits) attrs nG gp, update := u }]) :
    ∃ p, alts = [{ outcome := .ok p attrs nG gp, update := u }] ∧ p >>> bits = pa >>> bits := by
  rcases alts with _ | ⟨⟨o, old⟩, rest⟩
  · cases same
  rcases rest with _ | ⟨a, rest⟩
  · cases o <;> simp [pageAlt] at same
    obtain ⟨⟨page, rfl, rfl, rfl⟩, rfl⟩ := same
    exact ⟨_, rfl, page⟩
  · simp [List.map] at same

/-- Translation of the bytes in one aligned A64 word uses the PC's configuration and the same
leaf update. The bytes use consecutive physical addresses even when a leaf update precedes the read.
-/
theorem fetchWord_translateLane (s : State) (va : BitVec 64) (c : Cfg)
    (config : cfgAt s va = some c) (aligned : va.toNat % 4 = 0) (pa : Nat) (u : Option LeafUpdate)
    (ok : okResult (translate c (memOf s) fetchAccess va) = some (pa, u))
    (i : Nat) (hi : i < 4) :
    cfgAt s (va + BitVec.ofNat 64 i) = some c ∧
      okResult (translate c (memOf s) fetchAccess (va + BitVec.ofNat 64 i)) = some (pa + i, u) := by
  let lane := va + BitVec.ofNat 64 i
  let bits := granuleBits c.tgx
  have laneNat : lane.toNat = va.toNat + i := fetchLane_toNat va aligned i hi
  have wide : 2 ≤ bits := Nat.le_trans (by decide : 2 ≤ 12) (granuleBits_ge c.tgx)
  have samePage : va.toNat >>> bits = lane.toNat >>> bits := by
    rw [laneNat, alignedBlock _ _ _ aligned hi wide]
  have ⟨attrs, nG, gp, alternatives⟩ := okResult_singleton _ pa u ok
  have uniform := (pageUniform c (memOf s) fetchAccess va lane (cfgAt_wf config) samePage).2.2.2
  change (translate c (memOf s) fetchAccess lane).alts.map (pageAlt bits) =
    (translate c (memOf s) fetchAccess va).alts.map (pageAlt bits) at uniform
  rw [alternatives] at uniform
  obtain ⟨p, alts, page⟩ := pageAlt_singleton bits _ pa attrs nG gp u uniform
  have off := offsetKept c (memOf s) fetchAccess va ⟨.ok pa attrs nG gp, u⟩ pa attrs nG gp
    (by rw [alternatives]; exact List.mem_singleton_self _) rfl
  have laneOff := offsetKept c (memOf s) fetchAccess lane ⟨.ok p attrs nG gp, u⟩ p attrs nG gp
    (by rw [alts]; exact List.mem_singleton_self _) rfl
  have phys : p = pa + i := by
    change pa % (2 ^ bits) = va.toNat % (2 ^ bits) at off
    change p % (2 ^ bits) = lane.toNat % (2 ^ bits) at laneOff
    simp only [Nat.shiftRight_eq_div_pow] at page samePage
    have e0 := Nat.div_add_mod va.toNat (2 ^ bits)
    have e1 := Nat.div_add_mod lane.toNat (2 ^ bits)
    have e2 := Nat.div_add_mod pa (2 ^ bits)
    have e3 := Nat.div_add_mod p (2 ^ bits)
    rw [← samePage] at e1
    rw [page] at e3
    rw [← off] at e0
    rw [← laneOff, laneNat] at e1
    omega
  refine ⟨(fetchLane_cfg s va aligned i hi).trans config, ?_⟩
  change okResult (translate c (memOf s) fetchAccess lane) = _
  simp only [okResult, alts, phys]

private theorem fetchByte_closed (s : State) (va : BitVec 64) (c : Cfg) (pa : Nat) (u : Option
    LeafUpdate)
    (config : cfgAt s va = some c)
    (translated : okResult (translate c (memOf s) fetchAccess va) = some (pa, u)) {b : BitVec 8}
    (seen : el0FetchByte? s va = some b) :
    isMMIO pa = false ∧ (applyUpdate c.ee s.mem u).get? pa = some b := by
  cases device : isMMIO pa
  · exact ⟨rfl, by simpa [el0FetchByte?, config, translated, need, device] using seen⟩
  · simp [el0FetchByte?, config, translated, need, device] at seen

/-- A defined fetch word is assembled from four little-endian bytes at the single translated
physical address, after the walk's leaf update. -/
theorem fetchWord_physBytes (s : State) (va : BitVec 64) (c : Cfg)
    (config : cfgAt s va = some c) (aligned : va.toNat % 4 = 0)
    (w : BitVec 32) (fetched : fetchWord? s va = some w) :
    ∃ (pa : Nat) (u : Option LeafUpdate) (b0 b1 b2 b3 : BitVec 8),
      okResult (translate c (memOf s) fetchAccess va) = some (pa, u) ∧ isMMIO pa = false ∧
      (applyUpdate c.ee s.mem u).get? pa = some b0 ∧
      (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1 ∧
      (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2 ∧
      (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3 ∧
      w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0 := by
  unfold fetchWord? at fetched
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
      at fetched
  obtain ⟨b0, h0, b1, h1, b2, h2, b3, h3, word⟩ := fetched
  cases chosen : okResult (translate c (memOf s) fetchAccess va) with
  | none => simp [el0FetchByte?, config, chosen] at h0
  | some result =>
    obtain ⟨pa, u⟩ := result
    have ⟨device, byte0⟩ := fetchByte_closed s va c pa u config chosen h0
    have ⟨cfg1, ok1⟩ := fetchWord_translateLane s va c config aligned pa u chosen 1 (by decide)
    have ⟨cfg2, ok2⟩ := fetchWord_translateLane s va c config aligned pa u chosen 2 (by decide)
    have ⟨cfg3, ok3⟩ := fetchWord_translateLane s va c config aligned pa u chosen 3 (by decide)
    have byte1 := (fetchByte_closed s (va + 1) c (pa + 1) u cfg1 ok1 h1).2
    have byte2 := (fetchByte_closed s (va + 2) c (pa + 2) u cfg2 ok2 h2).2
    have byte3 := (fetchByte_closed s (va + 3) c (pa + 3) u cfg3 ok3 h3).2
    exact ⟨pa, u, b0, b1, b2, b3, rfl, device, byte0, byte1, byte2, byte3, word.symm⟩

end IsaWitness.Std.UserView
