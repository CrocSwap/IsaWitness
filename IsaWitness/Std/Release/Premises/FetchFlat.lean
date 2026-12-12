/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.FetchAlternative
public import IsaWitness.Std.Release.Premises.ReadableLeaf
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

/-- Four little-endian bytes of a total virtual memory. -/
@[expose] def flatWordAt (f : BitVec 64 → BitVec 8) (v : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 ((f v).toNat + 256 * (f (v + 1)).toNat + 65536 * (f (v + 2)).toNat +
    16777216 * (f (v + 3)).toNat)

/-- The only byte agreement required is at the four code addresses, on defined reads. -/
theorem flatWordAt_eq_fetch {s : State} {v : BitVec 64} {w : BitVec 32}
    (f : BitVec 64 → BitVec 8)
    (hr : ∀ i : Fin 4, ReadableLeaf s (v + BitVec.ofNat 64 i.val))
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (v + BitVec.ofNat 64 i.val) = some b →
      f (v + BitVec.ofNat 64 i.val) = b)
    (hw : fetchWord? s v = some w) : flatWordAt f v = w := by
  have byte (i : Fin 4) (b : BitVec 8)
      (h : el0FetchByte? s (v + BitVec.ofNat 64 i.val) = some b) :
      f (v + BitVec.ofNat 64 i.val) = b := hm i b ((hr i).fetch_read h)
  unfold fetchWord? at hw
  rcases h0 : el0FetchByte? s v with _ | b0 <;> simp only [h0, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hw
  · cases hw
  rcases h1 : el0FetchByte? s (v + 1) with _ | b1 <;> simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hw
  · cases hw
  rcases h2 : el0FetchByte? s (v + 2) with _ | b2 <;> simp only [h2, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hw
  · cases hw
  rcases h3 : el0FetchByte? s (v + 3) with _ | b3 <;> simp only [h3, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hw
  · cases hw
  have e0 : f v = b0 := by simpa using byte 0 b0 (by simpa using h0)
  have e1 : f (v + 1) = b1 := byte 1 b1 h1
  have e2 : f (v + 2) = b2 := byte 2 b2 h2
  have e3 : f (v + 3) = b3 := byte 3 b3 h3
  cases hw
  unfold flatWordAt
  rw [e0, e1, e2, e3]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_cast, BitVec.append_eq, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hor (x y : Nat) (hy : y < 2 ^ 8) : x * 2 ^ 8 ||| y = x * 2 ^ 8 + y := by
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hy]
  rw [hor _ _ b0.isLt, hor _ _ b1.isLt, hor _ _ b2.isLt]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem RunPremises.altWord_eq_flat {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : RunPremises s c acc) (f : BitVec 64 → BitVec 8)
    (hal : s.regs._PC.toNat % 4 = 0)
    (hr : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b) :
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        readWordLE (applyUpdate c.ee s.mem alt.update) pa = flatWordAt f s.regs._PC :=
  h.altWord_of_fetch (P := fun w => w = flatWordAt f s.regs._PC) hal
    (fun _ hw => (flatWordAt_eq_fetch f hr hm hw).symm)

end
end IsaWitness.Std.Release
