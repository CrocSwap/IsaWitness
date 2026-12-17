/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Waypoint.CardEntryStart
/-!
# `Release.Export.Waypoint.CardEntryView`: EL0 bytes at the recorded card entry

The 140 code bytes at the PC (`lb + 0x1ca878`) are EL0-readable with the footprint values and
EL0-fetchable; the 40 bytes of each argument object (`x0`, `x1`: header and 4 limbs) are
EL0-readable with the footprint values. Every check is at the low-half configuration
(`cfgAt stS 0`) over the state's byte function `b`; no hash-map evaluation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace IsaWitness.Release.Export.Waypoint.CardEntry
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Release.Export.Waypoint

section V
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def inRam (pa : Nat) : Bool := decide (pa < 0x6000 ∨ (0x20000 ≤ pa ∧ pa < 0x24000))

def rdChk (va : BitVec 64) (pa0 : Nat) : Option Cfg → Bool
  | some c => !va.getLsbD 55 &&
    match okResult (translate c b ⟨false, true, false, true⟩ va) with
    | some (pa, none) => !isMMIO pa && pa == pa0 && inRam pa
    | _ => false
  | none => false

def ftChk (va : BitVec 64) : Option Cfg → Bool
  | some c => !va.getLsbD 55 &&
    (okResult (translate c b ⟨true, false, false, true⟩ va)).isSome
  | none => false

theorem readRange (va0 : BitVec 64) (pa0 n : Nat)
    (h : (List.range n).all (fun i => rdChk (va0 + BitVec.ofNat 64 i) (pa0 + i)
      (cfgAt stS 0#64)) = true) (i : Nat) (hi : i < n) :
    el0ReadByte? stS (va0 + BitVec.ofNat 64 i) = some (b (pa0 + i)) := by
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  cases e : cfgAt stS 0#64 with
  | none => rw [e] at h1; cases h1
  | some c =>
    rw [e] at h1
    simp only [rdChk, Bool.and_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨b55, h2⟩ := h1
    unfold el0ReadByte?
    rw [IsaWitness.Std.UserView.cfgAt_sameVARange stS _ 0#64 (by rw [b55]; decide), e, mem]
    cases hr : okResult (translate c b ⟨false, true, false, true⟩ (va0 + BitVec.ofNat 64 i)) with
    | none => simp only [hr] at h2; cases h2
    | some p =>
      obtain ⟨pa, u⟩ := p
      cases u with
      | some _ => simp only [hr] at h2; cases h2
      | none =>
        simp only [hr, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
        obtain ⟨⟨mmio, rfl⟩, rng⟩ := h2
        simp only [inRam, decide_eq_true_eq] at rng
        simp only [Bind.bind, Option.bind, hr, need, mmio, Bool.not_false, ite_true, applyUpdate]
        change (mkState IscVarL.stS rec ram b).mem.get? (pa0 + i) = _
        rw [mkState_get?, if_pos ((in_ram _).mpr rng)]

theorem fetchRange (va0 : BitVec 64) (n : Nat)
    (h : (List.range n).all (fun i => ftChk (va0 + BitVec.ofNat 64 i) (cfgAt stS 0#64)) = true)
    (i : Nat) (hi : i < n) : (el0FetchPA? stS (va0 + BitVec.ofNat 64 i)).isSome := by
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  cases e : cfgAt stS 0#64 with
  | none => rw [e] at h1; cases h1
  | some c =>
    rw [e] at h1
    simp only [ftChk, Bool.and_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨b55, h2⟩ := h1
    unfold el0FetchPA?
    rw [IsaWitness.Std.UserView.cfgAt_sameVARange stS _ 0#64 (by rw [b55]; decide), e, mem]
    cases hr : okResult (translate c b ⟨true, false, false, true⟩ (va0 + BitVec.ofNat 64 i)) with
    | none => simp only [hr, Option.isSome_none] at h2; cases h2
    | some p => simp [hr]

private theorem codeR : (List.range 140).all (fun i => rdChk (0xffffe3bca878#64 +
    BitVec.ofNat 64 i) (0x20878 + i) (cfgAt stS 0#64)) = true := by decide +kernel

private theorem codeF : (List.range 140).all (fun i => ftChk (0xffffe3bca878#64 +
    BitVec.ofNat 64 i) (cfgAt stS 0#64)) = true := by decide +kernel

private theorem objAR : (List.range 40).all (fun i => rdChk (0xffffe4337bb8#64 +
    BitVec.ofNat 64 i) (0x21bb8 + i) (cfgAt stS 0#64)) = true := by decide +kernel

private theorem objBR : (List.range 40).all (fun i => rdChk (0xffffe3a54d40#64 +
    BitVec.ofNat 64 i) (0x22d40 + i) (cfgAt stS 0#64)) = true := by decide +kernel

/-- The 140 code bytes from the PC: EL0-readable with the footprint value. -/
theorem codeRead (i : Nat) (hi : i < 140) :
    el0ReadByte? stS (0xffffe3bca878#64 + BitVec.ofNat 64 i) = some (b (0x20878 + i)) :=
  readRange _ _ 140 codeR i hi

/-- The 140 code bytes from the PC: EL0-fetchable. -/
theorem codeFetch (i : Nat) (hi : i < 140) :
    (el0FetchPA? stS (0xffffe3bca878#64 + BitVec.ofNat 64 i)).isSome :=
  fetchRange _ 140 codeF i hi

/-- Object A (`x0`), 40 bytes: EL0-readable with the footprint value. -/
theorem objARead (i : Nat) (hi : i < 40) :
    el0ReadByte? stS (0xffffe4337bb8#64 + BitVec.ofNat 64 i) = some (b (0x21bb8 + i)) :=
  readRange _ _ 40 objAR i hi

/-- Object B (`x1`), 40 bytes: EL0-readable with the footprint value. -/
theorem objBRead (i : Nat) (hi : i < 40) :
    el0ReadByte? stS (0xffffe3a54d40#64 + BitVec.ofNat 64 i) = some (b (0x22d40 + i)) :=
  readRange _ _ 40 objBR i hi

end V

end IsaWitness.Release.Export.Waypoint.CardEntry
