/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 1500000

private theorem hasGranule_returns (tgx : TGx) (s : State) :
    ∃ yes, AArch64_HaveS1TG tgx s = .ok yes s := by
  cases tgx <;> exact ⟨_, rfl⟩

private theorem tg0Imp_returns (s : State) :
    ∃ raw, __IMPDEF_bits 2 "TG0 encoded granule size" s = .ok raw s :=
  ⟨_, rfl⟩

private theorem tg1Imp_returns (s : State) :
    ∃ raw, __IMPDEF_bits 2 "TG1 encoded granule size" s = .ok raw s :=
  ⟨_, rfl⟩

/-- The TG0 query returns for every register encoding, including when the
model reads its implementation-defined fallback for a reserved granule. -/
theorem decodeTG0_returns (raw : BitVec 2) (s : State) :
    ∃ tgx t, AArch64_S1DecodeTG0 raw s = .ok tgx t ∧ t.regs = s.regs := by
  let t := bumpState 1253 s
  have sampled : ∃ value, (do let label ← PreSail.occLabel 1253; undefined_TGx label ()) s =
      .ok value t := ⟨_, rfl⟩
  obtain ⟨seed, ran⟩ := sampled
  obtain ⟨fallback, fallbackRan⟩ := tg0Imp_returns t
  let adjusted := if raw == 3#2 then fallback else raw
  let decode (b : BitVec 2) := match b with
    | 0#2 => TGx.TGx_4KB
    | 1#2 => TGx.TGx_64KB
    | 2#2 => TGx.TGx_16KB
    | _ => seed
  have chooseInput :
      (if raw == 3#2 then __IMPDEF_bits 2 "TG0 encoded granule size" else pure raw) t =
        .ok adjusted t := by
    unfold adjusted
    split <;> simp only [fallbackRan, pure_apply]
  obtain ⟨supported, test⟩ := hasGranule_returns (decode adjusted) t
  let final :=
    if supported then decode adjusted
    else match fallback with
      | 0#2 => TGx.TGx_4KB
      | 1#2 => TGx.TGx_64KB
      | 2#2 => TGx.TGx_16KB
      | _ => decode adjusted
  refine ⟨final, t, ?_, rfl⟩
  unfold AArch64_S1DecodeTG0
  simp only [Regime.bind_okS ran, Regime.bind_okS chooseInput]
  change (AArch64_HaveS1TG (decode adjusted) >>= _) t = .ok final t
  rw [Regime.bind_okS test]
  cases supported <;> simp only [final, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte,
    Regime.bind_okS fallbackRan, pure_apply]
  all_goals rcases bit2_cases fallback with rfl | rfl | rfl | rfl <;> rfl

/-- The TG1 query includes both encoded address sizes and the concrete model
fallback when the control register encodes a reserved granule. -/
theorem decodeTG1_returns (raw : BitVec 2) (s : State) :
    ∃ tgx t, AArch64_S1DecodeTG1 raw s = .ok tgx t ∧ t.regs = s.regs := by
  let t := bumpState 1254 s
  have sampled : ∃ value, (do let label ← PreSail.occLabel 1254; undefined_TGx label ()) s =
      .ok value t := ⟨_, rfl⟩
  obtain ⟨seed, ran⟩ := sampled
  obtain ⟨fallback, fallbackRan⟩ := tg1Imp_returns t
  let adjusted := if raw == 0#2 then fallback else raw
  let decode (b : BitVec 2) := match b with
    | 2#2 => TGx.TGx_4KB
    | 3#2 => TGx.TGx_64KB
    | 1#2 => TGx.TGx_16KB
    | _ => seed
  have chooseInput :
      (if raw == 0#2 then __IMPDEF_bits 2 "TG1 encoded granule size" else pure raw) t =
        .ok adjusted t := by
    unfold adjusted
    split <;> simp only [fallbackRan, pure_apply]
  obtain ⟨supported, test⟩ := hasGranule_returns (decode adjusted) t
  let final :=
    if supported then decode adjusted
    else match fallback with
      | 2#2 => TGx.TGx_4KB
      | 3#2 => TGx.TGx_64KB
      | 1#2 => TGx.TGx_16KB
      | _ => decode adjusted
  refine ⟨final, t, ?_, rfl⟩
  unfold AArch64_S1DecodeTG1
  simp only [Regime.bind_okS ran, Regime.bind_okS chooseInput]
  change (AArch64_HaveS1TG (decode adjusted) >>= _) t = .ok final t
  rw [Regime.bind_okS test]
  cases supported <;> simp only [final, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte,
    Regime.bind_okS fallbackRan, pure_apply]
  all_goals rcases bit2_cases fallback with rfl | rfl | rfl | rfl <;> rfl

end IsaWitness.Std.UserView.Decode
end
