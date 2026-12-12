/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase

/-!
# S3 census: decoded `MRS` / `MSR` encoding fields are in range at the `.sys` read / write calls (D338)

`SysEncQ` is `EncQ` of `S3PartTakenFinalScopedEnc` with the `EncRange` body inlined, so the two agree by `Iff.rfl`.
`EncProgs w`: every program of the witness meets `SysEncQ` at each call. Forms without the `.sys` call kind close by
their declared call kinds (`encProgs_of_calls`); the six `.sys` forms (`Mrs`/`Msr` keyed, `MsrImmediate`, `Sys`,
`Sysl`, `Sysp`) need their own per-form proofs.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The `MRS` / `MSR` encoding fields lie within their bit widths (the `EncRange` body). -/
@[expose] def EncRangeC (op0 op1 crn crm op2 : Int) : Prop :=
  (0 ≤ op0 ∧ op0 ≤ 3) ∧ (0 ≤ op1 ∧ op1 ≤ 7) ∧ (0 ≤ crn ∧ crn ≤ 15) ∧ (0 ≤ crm ∧ crm ≤ 15) ∧ (0 ≤ op2 ∧ op2 ≤ 7)

/-- The census call condition of D338: encoding fields in range at each `.sys` read / write call. -/
@[expose] def SysEncQ : ∀ {α : Type}, State → Call α → Prop
  | _, _, .sys (.read op0 op1 crn crm op2 _) => EncRangeC op0 op1 crn crm op2
  | _, _, .sys (.write op0 op1 crn crm op2 _) => EncRangeC op0 op1 crn crm op2
  | _, _, _ => True

/-- Every program of the witness meets `SysEncQ` at each call. -/
@[expose] def EncProgs {f : Form} (w : FormWitness f) : Prop :=
  ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs @SysEncQ (fun _ => True)

theorem sysEncQ_of_kind {α : Type} (u : State) (c : Call α) (h : c.kind ≠ .sys) : SysEncQ u c := by
  unfold SysEncQ
  split
  · exact absurd rfl h
  · exact absurd rfl h
  · trivial

/-- Forms without the `.sys` call kind meet `SysEncQ` by their declared call kinds. -/
theorem encProgs_of_calls {f : Form} {w : FormWitness f} (h : CallKind.sys ∉ w.effects.calls) : EncProgs w :=
  fun c hc real _ x => callArgs_of_calls (fun u call hk => sysEncQ_of_kind u call (fun he => h (he ▸ hk)))
    (w.effects.calls_ok c hc real x)

/-- Non-vacuity: `SysEncQ` holds at an in-range read and fails at `CRm = 24`. -/
theorem encRangeC_sat : EncRangeC 3 3 9 12 0 := by unfold EncRangeC; omega
theorem not_encRangeC_crm24 : ¬ EncRangeC 3 3 14 24 0 := by unfold EncRangeC; omega

end

end IsaWitness.Std.Cycle.Proof
