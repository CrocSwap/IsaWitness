/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.RL.Tactic
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Step.Shims

@[expose] public section
variable [IsaWitness.ModelIface.Step.StepFacts]

/-! v10 `UserView.Fetch.Internal.FetchCongr` (D854 port, surge-program-a): `runVal_write` and the `BtypeKeep`/`StepKeep` write-keep predicates; the
`cfgAt` lemmas are `Fetch.FetchControl.Facts` fields (generated closures run past the 20 s cap). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std (State)
set_option Elab.async false
namespace IsaWitness.Std.UserView.FetchCongr
open IsaWitness.Std.Translate

write_keep BtypeKeep : Register.BTypeCompatible
write_keep StepKeep : Register.__InstructionStep

theorem runVal_write {α τ : Type} {r : RegisterRef Regs τ} {f : SailM α} (h : WKeep r f)
    (v : τ) (s : State) : runVal f (W r v s) = runVal f s := by
  have eqRun := run_eq r h v s
  change f (W r v s) = _ at eqRun
  unfold runVal
  rw [eqRun]
  cases f s <;> rfl

end IsaWitness.Std.UserView.FetchCongr
