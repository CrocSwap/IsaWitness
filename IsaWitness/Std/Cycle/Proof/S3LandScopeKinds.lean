/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S7Inventory
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
public import IsaWitness.Std.Cycle.AllForms
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import IsaWitness.Std.Base.Inventory.Enum

/-!
# A30 (generic part): the land scope from the call kinds (census A30, decision 283)

`LandScopeQ` restricts only `.sys` calls (the IMPLEMENTATION DEFINED space and DC GVA / GZVA) and `.defect` calls. A
program whose call kinds avoid `.sys`, `.sysInstr128` and `.defect _` meets it at every call (`ca_land_of_calls`).
Every form of `fullInventory` declares its call kinds (`FormEffects.calls`, proved by `calls_ok`); a Bool checker
over `allForms` shows that only eight forms declare such a kind (`landSpecial`: LDXP, LDAXP, MRS, MSR (register),
MSR (immediate), SYS, SYSL, SYSP). Those are the per-form part of A30.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section

/-- The call kinds `LandScopeQ` does not restrict. -/
def landKindOK : CallKind → Bool
  | .sys => false
  | .sysInstr128 => false
  | .defect _ => false
  | _ => true

/-- **Generic part**: a program whose call kinds are all `landKindOK` meets `LandScopeQ` at every call. -/
theorem ca_land_of_calls {cs : List CallKind} (hcs : ∀ k ∈ cs, landKindOK k = true) {p : Prog} (h : p.Calls cs) :
    ∀ {G : Regs → Prop}, p.CallArgs @LandScopeQ G := by
  induction h with
  | done => intro _; exact .done
  | setRegs _ ih => intro _; exact .setRegs ih
  | bump _ ih => intro _; exact .bump ih
  | skip _ ih => intro _; exact .skip ih
  | peek _ ih => intro _; exact .peek fun v => ih v
  | choose _ ih => intro _; exact .choose fun v => ih v
  | test _ _ iht ihe => intro _; exact .test iht ihe
  | raise => intro _; exact .raise
  | @call α c k hk _ ih =>
    intro G
    refine .call (fun s _ => ?_) (fun v => ih v)
    have hd := hcs _ (hk s)
    generalize c s = call at hd ⊢
    cases call with
    | sys op => cases op <;> simp [Call.kind, landKindOK] at hd
    | defect d => simp [Call.kind, landKindOK] at hd
    | _ => exact trivial

/-- The eight forms whose declared call kinds include `.sys`, `.sysInstr128` or `.defect _`. -/
def landSpecial : Form → Bool
  | .«ldaxp_aarch64_instrs_memory_exclusive_pair» => true
  | .«ldxp_aarch64_instrs_memory_exclusive_pair» => true
  | .«mrs_aarch64_instrs_system_register_system» => true
  | .«msr_reg_aarch64_instrs_system_register_system» => true
  | .«msr_imm_aarch64_instrs_system_register_cpsr» => true
  | .«sys_aarch64_instrs_system_sysops» => true
  | .«sysl_aarch64_instrs_system_sysops» => true
  | .«sysp_aarch64_instrs_system_sysops_128» => true
  | _ => false

/-- The Bool checker: every inventory form is special or declares only `landKindOK` kinds. -/
noncomputable def landKindsCheck : Bool :=
  allForms.all (fun g => landSpecial g || match fullInventory g with
    | some W => W.effects.calls.all landKindOK
    | none => true)

theorem landKindsCheck_eq : landKindsCheck = true := by decide +kernel

/-- `allForms` lists the forms in constructor order (as in `S7Complete`). -/
private theorem allForms_ctorIdx : allForms.map Form.ctorIdx = List.range Form.count := by
  decide +kernel

private theorem allForms_mem (f : Form) : f ∈ allForms := by
  have h : f.ctorIdx ∈ allForms.map Form.ctorIdx :=
    allForms_ctorIdx ▸ List.mem_range.2 (Form.ctorIdx_lt f)
  obtain ⟨g, hg, he⟩ := List.mem_map.1 h
  have hgf : g = f := by rw [← Form.ofNat_ctorIdx g, he, Form.ofNat_ctorIdx]
  exact hgf ▸ hg

/-- **Soundness of the checker**: an inventory form is special, or every program of its witness meets `LandScopeQ`. -/
theorem land_of_inventory (f : Form) (W : FormWitness f) (hW : fullInventory f = some W) :
    landSpecial f = true ∨
      ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields) (G : Regs → Prop),
        (c.prog real x).CallArgs @LandScopeQ G := by
  have h := List.all_eq_true.mp landKindsCheck_eq f (allForms_mem f)
  rw [hW] at h
  rcases Bool.or_eq_true_iff.mp h with hs | hk
  · exact Or.inl hs
  · refine Or.inr fun c hc real _ x G => ca_land_of_calls ?_ (W.effects.calls_ok c hc real x)
    exact fun k hk' => List.all_eq_true.mp hk k hk'

end

end IsaWitness.Std.Cycle.Proof
