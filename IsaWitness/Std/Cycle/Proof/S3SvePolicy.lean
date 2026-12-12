/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusEncQ
public import IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase
public import IsaWitness.Std.Cycle.Proof.S3W11EncQ
public import IsaWitness.Std.Forms.Sve.Cntb.Effects
public import IsaWitness.Std.Forms.Sve.Dup.Effects
public import IsaWitness.Std.Forms.Sve.Ptrue.Effects
public import IsaWitness.Std.Forms.Sve.Whilelo.Effects
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Effects
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Effects
public import IsaWitness.Std.Forms.Sve.St1bBi.Effects
public import IsaWitness.Std.Forms.Sve.St1bBr.Effects

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Forms.Sve
namespace IsaWitness.Std.Cycle.Proof.Sve
set_option autoImplicit false
public section

/-- Only the declared call kinds matter for the three encoding and ESB checks. -/
@[expose] def CasePolicy (p : Prog) : Prop :=
  p.CallArgs @EncQ (fun _ => True) ∧ p.CallArgs @NotEsbCall (fun _ => True) ∧
    p.CallArgs @SysEncQ (fun _ => True)

theorem policy_of_calls {cs : List CallKind} {p : Prog} (h : p.Calls cs)
    (hs : CallKind.sys ∉ cs) (hu : CallKind.userSys ∉ cs) : CasePolicy p := by
  have enc {α : Type} (u : IsaWitness.Std.State) (c : Call α) (hk : c.kind ∈ cs) : EncQ u c := by
    have ne : c.kind ≠ .sys := fun he => hs (he ▸ hk)
    unfold EncQ
    split
    · exact absurd rfl ne
    · exact absurd rfl ne
    · trivial
  exact ⟨callArgs_of_calls (Q := @EncQ) enc h,
    callArgs_of_calls (Q := @NotEsbCall) (fun u c hk => notEsbCall_of_kind u c (fun he => hu (he ▸ hk))) h,
    callArgs_of_calls (Q := @SysEncQ) (fun u c hk => sysEncQ_of_kind u c (fun he => hs (he ▸ hk))) h⟩

theorem cntb_policy (see : Int) (c : Case Cntb.Fields) (hc : c ∈ EodCases.cases Cntb.body see [])
    (real : Type) [SailReal real] (x : Cntb.Fields) : CasePolicy (c.prog real x) :=
  policy_of_calls (Cntb.cntbCaseEffects see c hc real x).2.1 (by decide) (by decide)

theorem dup_policy (see : Int) (c : Case Dup.Fields) (hc : c ∈ EodCases.cases Dup.body see [])
    (real : Type) [SailReal real] (x : Dup.Fields) : CasePolicy (c.prog real x) :=
  policy_of_calls (Dup.dupCaseEffects see c hc real x).2.1 (by decide) (by decide)

theorem ptrue_policy (see : Int) (c : Case Ptrue.Fields) (hc : c ∈ EodCases.cases Ptrue.body see [])
    (real : Type) [SailReal real] (x : Ptrue.Fields) : CasePolicy (c.prog real x) :=
  policy_of_calls (Ptrue.ptrueCaseEffects see c hc real x).2.1 (by decide) (by decide)

theorem whilelo_policy (see : Int) (c : Case Whilelo.Fields) (hc : c ∈ EodCases.cases Whilelo.body see [])
    (real : Type) [SailReal real] (x : Whilelo.Fields) : CasePolicy (c.prog real x) :=
  policy_of_calls (Whilelo.whileloCaseEffects see c hc real x).2.1 (by decide) (by decide)

theorem ld1bBi_policy (see : Int) (c : Case Ld1bBi.Fields) (hc : c ∈ EodCases.cases Ld1bBi.body see [])
    (real : Type) [SailReal real] (x : Ld1bBi.Fields) : CasePolicy (c.prog real x) :=
  policy_of_calls (Ld1bBi.ld1bBiCaseEffects see c hc real x).2.1 (by decide) (by decide)

theorem ld1bBr_policy (see : Int) (c : Case Ld1bBr.Fields) (hc : c ∈ EodCases.cases Ld1bBr.body see [])
    (real : Type) [SailReal real] (x : Ld1bBr.Fields) : CasePolicy (c.prog real x) :=
  policy_of_calls (Ld1bBr.ld1bBrCaseEffects see c hc real x).2.1 (by decide) (by decide)

theorem st1bBi_policy (see : Int) (c : Case St1bBi.Fields) (hc : c ∈ EodCases.cases St1bBi.body see [])
    (real : Type) [SailReal real] (x : St1bBi.Fields) : CasePolicy (c.prog real x) :=
  policy_of_calls (St1bBi.st1bBiCaseEffects see c hc real x).2.1 (by decide) (by decide)

theorem st1bBr_policy (see : Int) (c : Case St1bBr.Fields) (hc : c ∈ EodCases.cases St1bBr.body see [])
    (real : Type) [SailReal real] (x : St1bBr.Fields) : CasePolicy (c.prog real x) :=
  policy_of_calls (St1bBr.st1bBrCaseEffects see c hc real x).2.1 (by decide) (by decide)

end
end IsaWitness.Std.Cycle.Proof.Sve
