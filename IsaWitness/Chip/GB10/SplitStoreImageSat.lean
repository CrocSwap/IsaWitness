/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SplitStoreCoupled
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10.SplitStore
set_option autoImplicit false
set_option maxRecDepth 50000

private abbrev stores : List (Bool × BitVec 64 × Nat) := [(true, 0xff8#64, 16)]

private theorem eight (n : Nat) (hn : n < (flatAccessBytes stores).length)
    (same : ∀ b, b ∈ (accBytes stores).take 8 ↔ b ∈ (accBytes stores).take n) :
    n = 8 := by
  have check : ∀ i : Fin 16, (true, some 0xfff) ∈ (accBytes stores).take i.val →
      (true, some 0x1000) ∉ (accBytes stores).take i.val → i.val = 8 := by decide +kernel
  exact check ⟨n, hn⟩ ((same _).mp (by decide +kernel)) (mt (same _).mpr (by decide +kernel))

private theorem separated (q : BitVec 64) :
    (true, q) ∈ (flatAccessBytes stores).take 8 → (true, q) ∉ (flatAccessBytes stores).drop 8 := by
  have check : ∀ b ∈ (flatAccessBytes stores).take 8, b ∉ (flatAccessBytes stores).drop 8 := by
    decide +kernel
  exact check _

/-- For an arbitrary flat starting state and payload the same eight-byte
prefix describes both the observation and every subsequently visible byte. -/
public theorem split_image_sat (v : BitVec 128) (f : State) (old : BitVec 64 → BitVec 8) :
    ∃ (s z : State) (a : AccessDescriptor),
      Prog.runWith (fun c => c.run) (pairProg a v) s = .error (.User (.Error_ExceptionTaken ())) z ∧
      Prog.runWith pairHandler (pairProg a v) f = .ok () (writeImage f 0xff8 16 v) ∧
      EventsPrefix s z ∧
      (∀ b, b ∈ runBytes s z ↔ b ∈ (accBytes [(true, 0xff8#64, 16)]).take 8) ∧
      ∀ q : BitVec 64, q.toNat < 2 ^ 55 →
        (∀ b, el0ReadByte? s q = some b → old q = b) →
        ∀ b, el0ReadByte? z q = some b →
          (if (true, q) ∈ (flatAccessBytes [(true, 0xff8#64, 16)]).take 8
            then imageByte (writeImage f 0xff8 16 v) q else old q) = b := by
  obtain ⟨s, z, a, hc, hr, hf, cut⟩ := pair_coupled v f
  have calls : (pairProg a v).Calls [.writeP] := .call (fun _ => List.mem_singleton_self _) (fun _ => .done)
  have safe : (pairProg a v).DrawsSafe := fun _ => trivial
  obtain ⟨n, hn, pref, bytes, image⟩ := hc.abort_image pair_replays calls (by decide) safe hf hr old
  have en := eight n hn (fun b => (cut.1.bytes b).symm.trans (bytes b))
  subst n
  exact ⟨s, z, a, hr, hf, pref, bytes, fun q hl ha => image q hl ha (separated q)⟩

end IsaWitness.Chip.GB10.SplitStore

