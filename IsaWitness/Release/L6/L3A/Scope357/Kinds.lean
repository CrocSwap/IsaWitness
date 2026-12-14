/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Premises
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.EsbFormOk

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace IsaWitness.Release.L6.L3A.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000


open IsaWitness.Forms.Table.SeeCleanData

def special : List Form :=
  [.ldaxp_aarch64_instrs_memory_exclusive_pair, .ldxp_aarch64_instrs_memory_exclusive_pair,
   .mrs_aarch64_instrs_system_register_system, .msr_reg_aarch64_instrs_system_register_system,
   .msr_imm_aarch64_instrs_system_register_cpsr, .sys_aarch64_instrs_system_sysops,
   .sysl_aarch64_instrs_system_sysops, .sysp_aarch64_instrs_system_sysops_128]

def ordinary : CallKind → Bool
  | .sys | .sysInstr128 | .defect _ => false
  | _ => true

private def check (f : Form) : Bool :=
  match fullData f with
  | none => true
  | some d => decide (f ∈ special) || d.calls.all ordinary

private theorem checked : allForms.all check = true := by decide +kernel

private theorem member (f : Form) : f ∈ allForms := by
  have hlt : f.ctorIdx < 786 := by cases f <;> decide
  have hmap : allForms.map Form.ctorIdx = List.range 786 := by decide +kernel
  have h : f.ctorIdx ∈ allForms.map Form.ctorIdx := hmap ▸ List.mem_range.2 hlt
  obtain ⟨g, hg, eq⟩ := List.mem_map.1 h
  have he := Form.ofNat_ctorIdx g
  rw [eq, Form.ofNat_ctorIdx] at he
  exact he ▸ hg

theorem ordinary_calls {f : Form} {d : FormData f} (hd : fullData f = some d)
    (h : f ∉ special) {p : Prog} (calls : p.Calls d.calls) :
    ∀ {G : Regs → Prop}, p.CallArgs @LandScopeQ357S G := by
  have good := List.all_eq_true.mp checked f (member f)
  simp [check, hd, h] at good
  induction calls with
  | done => intro _; trivial
  | setRegs _ ih => intro _; exact ih
  | bump _ ih => intro _; exact ih
  | skip _ ih => intro _; exact ih
  | peek _ ih => intro _ v; exact ih v
  | choose _ ih => intro _ v; exact ih v
  | test _ _ iht ihe => intro _; exact ⟨iht, ihe⟩
  | @call _ c _ hk _ ih =>
    intro _
    refine ⟨fun u _ => ?_, fun v => ih v⟩
    have ok := good _ (hk u)
    generalize c u = call at ok ⊢
    cases call with
    | sys op => cases op <;> simp [Call.kind, ordinary] at ok
    | defect d => simp [Call.kind, ordinary] at ok
    | _ => exact ⟨⟨trivial, trivial⟩, trivial⟩
  | raise => intro _; trivial

end IsaWitness.Release.L6.L3A.Scope357
