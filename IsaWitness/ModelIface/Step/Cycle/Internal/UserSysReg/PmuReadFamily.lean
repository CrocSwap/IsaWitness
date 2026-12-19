/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Tactic

public section
open Lean Elab Term Meta ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false
set_option maxRecDepth 8000

/-- Abstract only those literal indices that differ between registers zero and one. -/
private meta def indexBody (i x y : Expr) : MetaM Expr := do
  if x == y then return x
  match x, y with
  | .lit (.natVal 0), .lit (.natVal 1) => return i
  | .app f a, .app g b => return .app (← indexBody i f g) (← indexBody i a b)
  | .lam n t a k, .lam _ u b l =>
    unless t == u && k == l do throwError "different lambda binders"
    return .lam n t (← indexBody i a b) k
  | .letE n t v a k, .letE _ u w b l =>
    unless t == u && k == l do throwError "different let binders"
    return .letE n t (← indexBody i v w) (← indexBody i a b) k
  | .mdata _ a, .mdata _ b => indexBody i a b
  | _, _ => throwError "unexpected register difference {x} / {y}"

local elab "pmu_indexed% " zero:ident one:ident : term => do
  let a ← getConstInfo (← resolveGlobalConstNoOverload zero)
  let b ← getConstInfo (← resolveGlobalConstNoOverload one)
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    let some x := a.value? | throwError "missing register zero body"
    let some y := b.value? | throwError "missing register one body"
    let body ← indexBody i x y
    mkLambdaFVars #[i] body

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

set_option maxHeartbeats 800000 in
theorem pmuCounterRead (i : Nat) {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : SysRegCtx W sX E)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3)
    (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX E ((pmu_indexed% PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d
      PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640) i el op0 op1 crn op2 crm t) := by
  try dsimp only
  sysreg_proj_gt

set_option maxHeartbeats 800000 in
theorem pmuTypeRead (i : Nat) {W : Footprint} {sX : IsaWitness.Std.State}
    {E : IsaWitness.Std.State → Prop}
    (ctx : SysRegCtx W sX E)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3)
    (crm : BitVec 4) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX E ((pmu_indexed% PMEVTYPER_EL0_SysRegRead_303aca4655281092
      PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf) i el op0 op1 crn op2 crm t) := by
  try dsimp only
  sysreg_proj_gt

open Lean.Elab.Command
/-- Kernel-check a family instance at the exact type of the original Sail handler. -/
elab "#pmu_proj_gt " handler:ident family:ident idx:num : command => do
  let name := mkIdent (.mkSimple (handler.getId.getString! ++ "_gt"))
  elabCommand (← `(command|
    set_option maxRecDepth 4000 in
    set_option maxHeartbeats 400000 in
    theorem $name {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
        {E : IsaWitness.Std.State → Prop}
        (ctx : IsaWitness.ModelIface.Step.SysReg.Projected.SysRegCtx W sX E)
        (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
        (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
        (ht : 0 ≤ t ∧ t ≤ 31) :
        IsaWitness.ModelIface.Step.SysReg.Projected.GT W sX E
          ($handler el op0 op1 crn op2 crm t) := by
      exact $family $idx ctx el op0 op1 crn op2 crm t ht))

end IsaWitness.ModelIface.Step.SysReg.Projected
