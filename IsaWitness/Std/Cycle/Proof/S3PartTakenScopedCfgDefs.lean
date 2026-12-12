module
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScoped
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357

/-! # D363 definitions (definitions only, H6)

* `PartTakenScopedByCfg S`: `PartTakenScopedBy S` with the configuration `CfgScope s` as a premise on the run's ACTUAL start
  state, not in `Prog.CallArgs` (whose `.call` case quantifies over all states).
* `LandScopeQ357S`: `LandScopeQ357` with every `CfgScope u` conjunct removed: the structural word cuts only (D322 / D335 /
  D338, and D357's `PMXEVCNTR_EL0` `MRS`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **(d-taken), run-scoped, configuration at the actual start (D363).** `PartTakenScopedBy` with `CfgScope s` as a premise on
the run's actual start state; `S` (in `Prog.CallArgs`) is meant to be structural. -/
@[expose] def PartTakenScopedByCfg (S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc → CfgScope s →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
      (cs.prog real d.fields).CallArgs S (fun _ => True) →
    ∀ tE, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) tE →
      tE.regs.PSTATE.EL ≠ 0#2 →
      ∃ t cls, ExceptionOutcomeTaken (takenWrites d.witness.effects.writes ++ callWrites d.witness.effects.calls ++ [.bInt .SEE]) cls sX tE ∧
        SyncEnd tE t ∧ EdscrOk t

/-- `ExtraImpQS` without the configuration conjunct (structural). -/
@[expose] def ExtraImpQS0 : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, _, .sys op => SysRWScopeNoEnc op
  | _, _, _ => True

/-- **The structural land run scope (D363)**: `LandScopeQ357` without `CfgScope`; no dependence on the call state. -/
@[expose] def LandScopeQ357S {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  (LandScopeQ u c ∧ ExtraImpQS0 u c) ∧ PmxevReadQ c

end

end IsaWitness.Std.Cycle.Proof
