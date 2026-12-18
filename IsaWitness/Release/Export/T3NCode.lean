/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.T3NPage
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.T3NLaunch
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.L6Retry
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
open IsaWitness.Release.Export.CodeFetchView
private def valid (v : BitVec 64) (a : Nat) : Bool :=
  (cfgAt launch v).any fun cc =>
    (match okResult (translate cc byte ⟨false,true,false,true⟩ v) with | some (b,none) => b == a | _ => false) &&
    (okResult (translate cc byte fetchAccess v)).isSome

private theorem validResult (x : Option (Nat × Option LeafUpdate)) (a : Nat)
    (h : (match x with | some (b,none) => b == a | _ => false) = true) : x = some (a,none) := by
  split at h
  · rw [beq_iff_eq.mp h]
  · contradiction

private theorem atByte {s : State} (p : Page s) (v : BitVec 64) (a : Nat)
    (ha : 0x20000 ≤ a ∧ a < 0x21000) (h : valid v a = true) :
    el0ReadByte? s v = some (byte a) ∧ (el0FetchPA? s v).isSome := by
  rw [p.guard]
  have hm : memOf s = byte := by rw [← mem]; unfold memOf; rw [p.same]
  unfold el0ReadByte? el0FetchPA?
  rw [p.cfg, hm, mem]
  unfold valid at h
  rcases hc : cfgAt launch v with _ | c
  · rw [hc] at h; cases h
  rw [hc] at h
  simp only [Option.any_some, Bool.and_eq_true] at h
  obtain ⟨hr, hf⟩ := h
  have rho := validResult _ a hr
  cases hF : okResult (translate c byte fetchAccess v) with
  | none => rw [hF] at hf; cases hf
  | some z =>
    constructor
    · simp only [Option.bind_eq_bind, Option.bind_some, rho, need, applyUpdate]
      rw [show isMMIO a = false from (backed a (.inr ha)).2]
      simp only [Bool.not_false, Option.bind_some, lookup, (in_ram a).mpr (.inr ha), ↓reduceIte]
    · simp [fetchAccess] at hF
      simp [hF]
theorem code0 {s : State} (p : Page s) : CodeAtPC s 0xffffe3b2e0c0#64 0x1f#8 0x20#8 0x03#8 0xd5#8 := by
  have b0 := atByte p 0xffffe3b2e0c0#64 0x200c0 (by decide) (by decide +kernel)
  have b1 := atByte p 0xffffe3b2e0c1#64 0x200c1 (by decide) (by decide +kernel)
  have b2 := atByte p 0xffffe3b2e0c2#64 0x200c2 (by decide) (by decide +kernel)
  have b3 := atByte p 0xffffe3b2e0c3#64 0x200c3 (by decide) (by decide +kernel)
  exact ⟨b0.1, b1.1, b2.1, b3.1, b0.2, b1.2, b2.2, b3.2⟩

theorem code1 {s : State} (p : Page s) : CodeAtPC s 0xffffe3b2e0c4#64 0x1d#8 0#8 0x80#8 0xd2#8 := by
  have b0 := atByte p 0xffffe3b2e0c4#64 0x200c4 (by decide) (by decide +kernel)
  have b1 := atByte p 0xffffe3b2e0c5#64 0x200c5 (by decide) (by decide +kernel)
  have b2 := atByte p 0xffffe3b2e0c6#64 0x200c6 (by decide) (by decide +kernel)
  have b3 := atByte p 0xffffe3b2e0c7#64 0x200c7 (by decide) (by decide +kernel)
  exact ⟨b0.1, b1.1, b2.1, b3.1, b0.2, b1.2, b2.2, b3.2⟩

theorem code2 {s : State} (p : Page s) : CodeAtPC s 0xffffe3b2e0c8#64 0x1e#8 0#8 0x80#8 0xd2#8 := by
  have b0 := atByte p 0xffffe3b2e0c8#64 0x200c8 (by decide) (by decide +kernel)
  have b1 := atByte p 0xffffe3b2e0c9#64 0x200c9 (by decide) (by decide +kernel)
  have b2 := atByte p 0xffffe3b2e0ca#64 0x200ca (by decide) (by decide +kernel)
  have b3 := atByte p 0xffffe3b2e0cb#64 0x200cb (by decide) (by decide +kernel)
  exact ⟨b0.1, b1.1, b2.1, b3.1, b0.2, b1.2, b2.2, b3.2⟩

end IsaWitness.Release.Export.T3NLaunch
