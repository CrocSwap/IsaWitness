/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.S3.Hyp

@[expose] public section

/-! # Cycle.S3.Scope: foundational (statements only; text verbatim from the
signed-statement reference set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/Stmt/S3ScopedV1.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- The executed case program of every cycle run from `s` meets the call scope `S` at every call. -/
def S3RunScope (real : Type) [SailReal real] (S : ∀ {α : Type}, State → Call α → Prop) (inv : InventoryWitnesses)
    (s : State) : Prop :=
  ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    (cs.prog real d.fields).CallArgs S (fun _ => True)

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenFinalScopedImp.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions

/-- `MDSCR_EL1.TDCC = 1`: EL0 debug-communications accesses trap (decision 331; Linux initialises `MDSCR_EL1` to `TDCC`
only). -/
@[expose] def tdccAtom : Atom := .sys64 .MDSCR_EL1 12 1 1#1

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3W11CfgAtoms.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle
open Sail ArmFull ArmFull.Functions

/-- The EL0 system-PMU access atom: `MDSCR_EL1.EnSPM` (bit 34) is `0`. -/
def enSpmAtom : Atom := .sys64 .MDSCR_EL1 34 1 0#1

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3W11CfgAtoms.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle
open Sail ArmFull ArmFull.Functions

/-- The EL0 software-increment access atom: `PMUSERENR_EL0.SW` (bit 1) is `0`. -/
def pmuSwAtom : Atom := .sys64 .PMUSERENR_EL0 1 1 0#1

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenFinalScopedImp.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions

/-- **The kernel-maintained configuration at a system-register call** (decisions 315, 316, 321, recast pointwise): at the
call's own state, `MDSCR_EL1.EnSPM = 0`, `PMUSERENR_EL0.SW = 0`, and no `FEAT_S1PIE` / `FEAT_S1POE`, and `MDSCR_EL1.TDCC = 1` (decision 331). A statement about
the actual run, so satisfiable (every Linux state on GB10); the land theorem takes it as run scope, not as a premise
about all `S3Hyp` states. -/
@[expose] def CfgScope (u : IsaWitness.Std.State) : Prop :=
  enSpmAtom.holds u.regs = true ∧ pmuSwAtom.holds u.regs = true ∧
    featureAt u.regs .FEAT_S1PIE = false ∧ featureAt u.regs .FEAT_S1POE = false ∧ tdccAtom.holds u.regs = true

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PmxevReadScope.lean
namespace IsaWitness.Std.Cycle.Proof

/-- D357. Exclude precisely the PMXEVCNTR_EL0 MRS encoding, independently of Rt.
The model can fail its SEL < 31 assertion when FEAT_FGT is absent. -/
@[expose] def NotPmxevCntrEnc (op0 op1 crn crm op2 : Int) : Prop :=
  ¬ (op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 2)

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenScoped357.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

@[expose] def PmxevReadScope : SysOp → Prop
  | .read op0 op1 crn crm op2 _ => NotPmxevCntrEnc op0 op1 crn crm op2
  | _ => True

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenScoped357.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

@[expose] def PmxevReadQ : ∀ {α : Type}, Call α → Prop
  | _, .sys op => PmxevReadScope op
  | _, _ => True

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3SysCalls.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions

/-- **DC GVA / DC GZVA encodings** (decision 195): `op0 = 01, op1 = 011, CRn = C7, CRm = C4, op2 = 011 / 100`.
Architecturally UNDEFINED without FEAT_MTE2, but the model dispatches them by encoding alone and zeroes tag memory
(`AArch64_MemZero _ CacheType_Tag`). `SysTagZeroOut` says a SYS call is neither. -/
@[expose] def SysTagZeroOut (op0 op1 crn crm op2 : Int) : Prop :=
  (((((integer_subrange crm 3 0 == 0b0100#4) && (integer_subrange crn 3 0 == 0b0111#4)) &&
    (integer_subrange op0 1 0 == 0b01#2)) && (integer_subrange op1 2 0 == 0b011#3)) &&
    (integer_subrange op2 2 0 == 0b011#3 || integer_subrange op2 2 0 == 0b100#3)) = false

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3SysCalls.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions

/-- Decision 195 call scope: no `SYS` at the DC GVA / GZVA encodings (a model-fidelity defect, out of scope). -/
@[expose] def SysTagZeroScope : SysOp → Prop
  | .instr op0 op1 crn crm op2 _ => SysTagZeroOut op0 op1 crn crm op2
  | _ => True

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3TakenQ.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Forms.Branch
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- The signed IMPDEF scope (`S3HypBase.noImpDefSys`), as a call-argument fact: the encoding is outside
`op0 ∈ {01, 11}, CRn ∈ {1011, 1111}` (decision 109 D1). -/
def SysImpOut (op0 crn : Int) : Prop :=
  ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
    (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3CensusDefectScope.lean
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Cycle.Proof

/-- The IMPLEMENTATION DEFINED system-instruction space (op0 = 01, CRn = C11/C15) is out of scope (decision 173):
`accessCheck` does not reject it at EL0, so `SYS`/`SYSL`/`SYSP` reach `.sys` calls outside `SysImpOut`. -/
@[expose] public def SysImpScope : SysOp → Prop
  | .instr op0 _ crn _ _ _ => SysImpOut op0 crn
  | .instrR op0 _ crn _ _ _ => SysImpOut op0 crn
  | .instr128 op0 _ crn _ _ _ _ => SysImpOut op0 crn
  | .read128 op0 _ crn _ _ _ _ => SysImpOut op0 crn
  | .write128 op0 _ crn _ _ _ _ => SysImpOut op0 crn
  | _ => True

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenFinalScoped.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions

/-- **Call scope of the land theorem** (decisions 159, 160): no `SYS` / `SYSL` / `SYSP` into the IMPLEMENTATION
DEFINED SYS space (`SysImpScope`, decision 173; the `MSR` encoding exclusions were retired by decisions 172 and 184), no `SYS` at the
DC GVA / GZVA encodings (`SysTagZeroScope`, decision 195: the model does not gate them on FEAT_MTE2), and (decision 167) no `.defect` call (the reachable LDXP/LDAXP overlapping-register UNKNOWN draw). -/
@[expose] def CallScopeQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, _, .sys op => SysImpScope op ∧ SysTagZeroScope op
  | _, _, .defect _ => False
  | _, _, _ => True

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenFinalScoped.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions

/-- The land theorem's run scope `S` (decisions 160, 239): `CallScopeQ`. The memory conjunct `MemScopeQ` was dropped
once it became `True` (plan item 3.7, `memScopeQ_holds`). -/
@[expose] def LandScopeQ {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop := CallScopeQ u c

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3SysRegDispatchV2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- Not one of the PMU `MSR` encodings whose pre-phase rewrites `tempxt` (decision 322), nor `PMINTENSET_EL1` /
`PMINTENCLR_EL1` (3, 0, 9, 14, 1 / 2; decision 335: `X[t]` written before the EL0 trap). -/
def NotPmuTempxtEnc (op0 op1 crn crm op2 : Int) : Prop :=
  ¬ (op0 = 3 ∧ op1 = 3 ∧
      ((crn = 9 ∧ ((crm = 12 ∧ 0 ≤ op2 ∧ op2 ≤ 3) ∨ (crm = 14 ∧ op2 = 3) ∨ (crm = 13 ∧ (op2 = 1 ∨ op2 = 2)))) ∨
        (crn = 14 ∧ 8 ≤ crm ∧ crm ≤ 15))) ∧
  ¬ (op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ (op2 = 1 ∨ op2 = 2))

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3SysRegDispatchV2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- Not one of the GIC CPU-interface `MSR` encodings whose model writes `X[t]` before the EL0 trap (decision 335):
`ICC_BPR0_EL1` (3, 0, 12, 8, 3), `ICC_BPR1_EL1` (3, 0, 12, 12, 3), `ICC_CTLR_EL1` (3, 0, 12, 12, 4), `ICC_CTLR_EL3`
(3, 6, 12, 12, 4). -/
def NotGicTempxtEnc (op0 op1 crn crm op2 : Int) : Prop :=
  ¬ (op0 = 3 ∧ crn = 12 ∧
      ((op1 = 0 ∧ crm = 8 ∧ op2 = 3) ∨ (op1 = 0 ∧ crm = 12 ∧ (op2 = 3 ∨ op2 = 4)) ∨ (op1 = 6 ∧ crm = 12 ∧ op2 = 4)))

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3SysRegDispatchV2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- Not one of the debug `MSR` encodings whose pre-phase rewrites `tempxt` (decision 332, lane-a3). -/
def NotDbgTempxtEnc (op0 op1 crn crm op2 : Int) : Prop :=
  ¬ (op0 = 2 ∧ op1 = 0 ∧ ((crn = 0 ∧ op2 = 5) ∨ (crn = 7 ∧ op2 = 6 ∧ (crm = 8 ∨ crm = 9))))

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/SysReg/Internal/Dispatch/UnallocNoImpDef.lean
namespace IsaWitness.Std.Cycle.Proof.SysGen
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- The encoding is outside the IMPLEMENTATION DEFINED system-register space (`op0 ∈ {01, 11}` with
`CRn ∈ {1011, 1111}`). -/
def NotImpDefEnc (op0 : BitVec 2) (crn : BitVec 4) : Prop :=
  ((op0 == 0b01#2 || op0 == 0b11#2) && (crn == 0b1011#4 || crn == 0b1111#4)) = false

end IsaWitness.Std.Cycle.Proof.SysGen

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenFinalScopedEnc.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Cycle.Proof.SysGen

/-- `SysRWScopeV2` without `EncRange`. -/
@[expose] def SysRWScopeNoEnc : SysOp → Prop
  | .read op0 _ crn _ _ _ => NotImpDefEnc op0 crn
  | .write op0 op1 crn crm op2 _ => NotImpDefEnc op0 crn ∧ NotPmuTempxtEnc op0 op1 crn crm op2 ∧
      NotDbgTempxtEnc op0 op1 crn crm op2 ∧ NotGicTempxtEnc op0 op1 crn crm op2
  | _ => True

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenFinalScopedEnc.lean (old tree; missing from the refset closure)
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.SysGen

/-- `ExtraImpQ` without `EncRange`. -/
@[expose] def ExtraImpQS : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, u, .sys op => SysRWScopeNoEnc op ∧ CfgScope u
  | _, _, _ => True

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenFinalScopedEnc.lean (old tree; missing from the refset closure)
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.SysGen

/-- **The land run scope** (decision 338): `LandScopeQImp` without the decoded field ranges. -/
@[expose] def LandScopeQS {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop := LandScopeQ u c ∧ ExtraImpQS u c

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenScoped357.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

@[expose] def LandScopeQ357 {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  LandScopeQS u c ∧ PmxevReadQ c

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenScopedCfgDefs.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- `ExtraImpQS` without the configuration conjunct (structural). -/
@[expose] def ExtraImpQS0 : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, _, .sys op => SysRWScopeNoEnc op
  | _, _, _ => True

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PartTakenScopedCfgDefs.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- **The structural land run scope (D363)**: `LandScopeQ357` without `CfgScope`; no dependence on the call state. -/
@[expose] def LandScopeQ357S {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  (LandScopeQ u c ∧ ExtraImpQS0 u c) ∧ PmxevReadQ c

end IsaWitness.Std.Cycle.Proof

-- source: IsaWitness/Std/Cycle/Proof/S3PmxevReadScope.lean
namespace IsaWitness.Std.Cycle.Proof



end IsaWitness.Std.Cycle.Proof
