/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Arch.Interface.Translate.View

/-!
# `IsaWitness.ModelIface.Arch.Kit.UserView` — Arch-side UserView re-exports (D1180)

The 7 basic `IsaWitness.Std.UserView` projection lemmas (`projRegs_congr`, `projRegs_pc_el0`,
`projRegs_pc_el2`, `projRegs_nzcv_el0`, `projRegs_nzcv_el2`, `proj_regs`, `proj_mem`) live in
`IsaWitness.ModelIface.Step.Kit.UserView` only, eliminating the duplicate-constant collision
when importing both `ModelIface.Arch` and `ModelIface.Step` modules.
-/
