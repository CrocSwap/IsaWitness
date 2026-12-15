/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Bridge
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
# [X] `Release.Export.TwoRunAddSubImm`: CT0 two-run rules, ADD/ADDS/SUB/SUBS (immediate) (D1634)

The Grades single-step contract (`TwoRunStepP`) for the model's decoder on each form, for every
field value (operands, destination, immediate, shift), every instruction address and every real
carrier, from any public register set `pub` that contains the feature field and the PC, and any
public byte set. The output policy makes the written footprint secret (`Lab.drop`); the
observation (`gradeCycleObs`) is equal whatever the secret registers and bytes hold. Scope: the
normal retirement; the invariant is "no pending branch-target fault" (`NoBti`).
-/

public section
namespace IsaWitness.Release.Export.TwoRunAddSubImm
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Grades
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.AddSubImm IsaWitness.Forms.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.Release.Export.FormsStepDataProcImm
set_option autoImplicit false

variable (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (real : Type) [SailReal real] (x : Fields) (pc : Int)

/-- The output policy: `pub` without the written footprint. -/
@[expose] def outPolicy (S : Bool) : SecPolicy :=
  SecPolicy.ofLocs ((aluLab pub pubMem).drop (resultFootprint S x)).pub pubMem

include hf hpc

theorem add_twoRun :
    TwoRunStepP (fun s t => UserReady Add.form s ∧
        (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit) s = .ok () t)
      (SecPolicy.ofLocs pub pubMem) (outPolicy pub pubMem x false) (fun s => NoBti s.regs) :=
  twoRunStepP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pub false x hpc)
    (fun _ _ hu hu' hs => add_decode_pair hf real x pc hs step_add_data hu hu')

theorem adds_twoRun :
    TwoRunStepP (fun s t => UserReady Adds.form s ∧
        (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit) s = .ok () t)
      (SecPolicy.ofLocs pub pubMem) (outPolicy pub pubMem x true) (fun s => NoBti s.regs) :=
  twoRunStepP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pub true x hpc)
    (fun _ _ hu hu' hs => adds_decode_pair hf real x pc hs step_adds_data hu hu')

theorem sub_twoRun :
    TwoRunStepP (fun s t => UserReady Sub.form s ∧
        (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit) s = .ok () t)
      (SecPolicy.ofLocs pub pubMem) (outPolicy pub pubMem x false) (fun s => NoBti s.regs) :=
  twoRunStepP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint false x)) (fun _ h => h)
    (addSubImm_pc_pub false x hpc)
    (fun _ _ hu hu' hs => sub_decode_pair hf real x pc hs step_sub_data hu hu')

theorem subs_twoRun :
    TwoRunStepP (fun s t => UserReady Subs.form s ∧
        (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit) s = .ok () t)
      (SecPolicy.ofLocs pub pubMem) (outPolicy pub pubMem x true) (fun s => NoBti s.regs) :=
  twoRunStepP_of_pair (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (resultFootprint true x)) (fun _ h => h)
    (addSubImm_pc_pub true x hpc)
    (fun _ _ hu hu' hs => subs_decode_pair hf real x pc hs step_subs_data hu hu')

end IsaWitness.Release.Export.TwoRunAddSubImm
