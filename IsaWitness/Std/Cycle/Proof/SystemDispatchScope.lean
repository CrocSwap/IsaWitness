/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SystemDispatchDefs
import all IsaWitness.Std.Cycle.Proof.S3LandScopeSys
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Sysl
import all IsaWitness.Std.Forms.System.Sysp.Defs
import all IsaWitness.Std.Cycle.Proof.S3UserSysCallsT
public import IsaWitness.Std.Cycle.Proof.TimedWaitExit
public import IsaWitness.Std.Cycle.Proof.SupervisorObserved
public import IsaWitness.Std.Cycle.Proof.SystemSysOrder
public import IsaWitness.Std.Cycle.Proof.UserSysKeyedErr
import all IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Forms.System.KeyedWitness
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.Forms.System.Sysp
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.ErrorCensus
import all IsaWitness.Std.Forms.Table
public import IsaWitness.Std.Cycle.Proof.FaultCases
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
public import IsaWitness.Std.Cycle.Proof.CheckedVectorLogic
public import IsaWitness.Std.Cycle.Proof.DirectErrorCall
public import IsaWitness.Std.Cycle.Proof.SimpleErrorForm
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.Proof.ErrorQuietSets
public import IsaWitness.Std.Cycle.Proof.FormErrorProjection
public import IsaWitness.Std.Cycle.Proof.S3CensusInventoryV2
public import IsaWitness.Std.Cycle.Proof.S3CensusSlowV2Proved
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped
import all IsaWitness.Std.Cycle.Proof.S3FormInst
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun
public import IsaWitness.Std.Cycle.Proof.RaiseProjection
public import IsaWitness.Std.Cycle.Proof.OtherCycleRegs
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.RetryTailProjection
public import IsaWitness.Std.Release.Premises.SvcHost
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

open IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
open IsaWitness.Std.Forms.System IsaWitness.Std.Cycle.Proof.S3LandScope

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 16384 in
theorem systemDispatchScope_of_inventory {f : Form} {w : FormWitness f} (mem : f ∈ systemSys)
    (canon : fullInventory f = some w) :
    ∀ cs ∈ w.spec.cases, ∀ (R : Type) [SailReal R] x,
      (cs.prog R x).CallArgs @SystemDispatchScope (fun _ => True) := by
  simp only [systemSys, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · change some Mrs.keyedWitness = some w at canon
    obtain rfl := Option.some.inj canon
    land_cases
  · change some Msr.keyedWitness = some w at canon
    obtain rfl := Option.some.inj canon
    land_cases
  · change some MsrImmediate.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    land_cases
  · change some Sys.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    land_cases
  · change some Sysl.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    land_cases
  · change some Sysp.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    land_cases

end
end IsaWitness.Std.Cycle.Proof
