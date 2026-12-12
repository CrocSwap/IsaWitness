/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Word357Defs
public import IsaWitness.Std.Forms.System.KeyedWitness
public import IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.Registers.Defs
import all IsaWitness.Std.Forms.System.KeyedWitness

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] def RegQ357S : ∀ {α : Type}, State → Call α → Prop
  | _, _, .sys (.read a b n m d _) => read357S a b n m d
  | _, _, .sys (.write a b n m d _) => write357S a b n m d
  | _, _, _ => True

@[expose] def RegCases357S {f : Form} (w : FormWitness f) : Prop :=
  ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, WordOK357S (w.spec.encode x) →
    (c.prog real x).CallArgs @RegQ357S (fun _ => True)

theorem regCases357S_of_calls {f : Form} {w : FormWitness f} (h : CallKind.sys ∉ w.effects.calls) :
    RegCases357S w := by
  intro c hc real _ x _
  refine callArgs_of_calls ?_ (w.effects.calls_ok c hc real x)
  intro _ u call hk
  have hn : call.kind ≠ .sys := fun he => h (he ▸ hk)
  unfold RegQ357S
  split
  · exact absurd rfl hn
  · exact absurd rfl hn
  · trivial

open Forms.System

private theorem word_Mrs (x : Mrs.Fields) (h : WordOK357S (Mrs.encode x)) :
    read357S (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat := by
  have hh := h.2.1 (Mrs.encode_mask x)
  simpa only [regFields357S, Mrs.field_o0, Mrs.field_op1, Mrs.field_crn, Mrs.field_crm, Mrs.field_op2] using hh

theorem regCases357S_Mrs : RegCases357S Mrs.keyedWitness := by
  unfold RegCases357S
  ca_cases
  all_goals first | exact trivial | exact word_Mrs _ (by assumption)

private theorem word_Msr (x : Msr.Fields) (h : WordOK357S (Msr.encode x)) :
    write357S (2 + x.o0.toNat : Nat) x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat := by
  have hh := h.2.2 (Msr.encode_mask x)
  simpa only [regFields357S, Msr.field_o0, Msr.field_op1, Msr.field_crn, Msr.field_crm, Msr.field_op2] using hh

theorem regCases357S_Msr : RegCases357S Msr.keyedWitness := by
  unfold RegCases357S
  ca_cases
  all_goals first | exact trivial | exact word_Msr _ (by assumption)

end
end IsaWitness.Std.Cycle.Proof
