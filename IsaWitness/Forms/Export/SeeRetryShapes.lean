/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Forms.Table.SeeRetryShapes

/-!
# [X] Forms SEE-retry shapes export (D1009)

Exports `fullData_raisers_seeShape` for all 14 `seeRaiserForms14` for `Release` consumption
(C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Export.SeeRetryShapes
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Table.SeeCleanData
open IsaWitness.Forms.Table.SeeRetryShapes

public section

abbrev seeRaiserForms14 := IsaWitness.Forms.Table.SeeRetryShapes.seeRaiserForms14
abbrev hintSeeWords := IsaWitness.Forms.Table.SeeRetryShapes.hintSeeWords
abbrev raiserWordCond := IsaWitness.Forms.Table.SeeRetryShapes.raiserWordCond
abbrev ProgSeeShape := IsaWitness.Forms.Table.SeeRetryShapes.ProgSeeShape

theorem fullData_raisers_seeShape (f : Form) (d : FormData f)
    (hR : f ∈ seeRaiserForms14) (hd : fullData f = some d) :
    ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : d.Fields),
      ProgSeeShape f.seeIndex (raiserWordCond f (d.encode x)) (c.prog real x) :=
  IsaWitness.Forms.Table.SeeRetryShapes.fullData_raisers_seeShape f d hR hd

theorem fullData_sisd4_noSee (f : Form) (d : FormData f)
    (h18 : f ∈ IsaWitness.Forms.Table.SeeCleanData.seeRaiserForms18)
    (h14 : f ∉ seeRaiserForms14) (hd : fullData f = some d) :
    ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : d.Fields),
      IsaWitness.Forms.Table.SeeCleanRaisers.ProgNoSee (c.prog real x) :=
  IsaWitness.Forms.Table.SeeRetryShapes.fullData_sisd4_noSee f d h18 h14 hd

end

end IsaWitness.Forms.Export.SeeRetryShapes
