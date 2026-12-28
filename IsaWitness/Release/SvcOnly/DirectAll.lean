/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Remaining
public import IsaWitness.Release.SvcOnly.Group00
public import IsaWitness.Release.SvcOnly.Group01
public import IsaWitness.Release.SvcOnly.Group02
public import IsaWitness.Release.SvcOnly.Group03
public import IsaWitness.Release.SvcOnly.Group04
public import IsaWitness.Release.SvcOnly.Group05
public import IsaWitness.Release.SvcOnly.Group06
public import IsaWitness.Release.SvcOnly.Group07
public import IsaWitness.Release.SvcOnly.Group08
public import IsaWitness.Release.SvcOnly.Group09
public import IsaWitness.Release.SvcOnly.Group10
public import IsaWitness.Release.SvcOnly.Group11

@[expose] public section
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Release.Export.FormInventory IsaWitness.Cycle.Proof.User
open IsaWitness.Release.Export.SvcOnly.DirectKit
namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private noncomputable def needsDirect (f : Form) : Bool :=
  match fullInventory f with
  | none => false
  | some w => w.effects.calls.contains .takeException

private theorem selected :
    allForms.filter needsDirect =
      group00 ++ group01 ++ group02 ++ group03 ++
      group04 ++ group05 ++ group06 ++ group07 ++
      group08 ++ group09 ++ group10 ++ group11 := by
  decide +kernel

private theorem selected_checked : Checked (allForms.filter needsDirect) := by
  rw [selected]
  exact IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (IsaWitness.Release.Export.SvcOnly.DirectKit.append (group00_ok) group01_ok) group02_ok) group03_ok) group04_ok) group05_ok) group06_ok) group07_ok) group08_ok) group09_ok) group10_ok) group11_ok

theorem directArgs (real : Type) [SailReal real] [SailReal.Laws real] :
    AllArgs real (fun _ _ => @directArg) := by
  intro inv s c acc sF sX sExec drawn w d cs H _ _ _ _ _ form
  by_cases has : CallKind.takeException ∈ d.witness.effects.calls
  · have mem : d.form ∈ allForms := by
      rcases form.2.2 with ⟨cl, _⟩ | ⟨_, _, _, _, _, _, _, _, ca, _⟩
      · have h := classify_form cl
        unfold classifyForm at h
        exact List.mem_of_find?_eq_some h
      · have h := classifyAbove_form ca
        unfold classifyFormAbove at h
        exact List.mem_of_find?_eq_some h
    have canon := H.invCanon _ _ d.inInv
    have chosen : d.form ∈ allForms.filter needsDirect :=
      List.mem_filter.mpr ⟨mem, by simp [needsDirect, canon, has]⟩
    exact selected_checked _ chosen _ canon cs form.1 real d.fields
  · exact ((d.witness.effects.calls_ok cs form.1 real d.fields).direct_of_absent has).args _

theorem every_of_systems (real : Type) [SailReal real] [SailReal.Laws real]
    (sys : AllArgs real systemArg) : Every real :=
  every_of_args real (directArgs real) sys

end IsaWitness.Release.Export.SvcOnly
