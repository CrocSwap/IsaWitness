/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.EodCases

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Forms.System

set_option autoImplicit false

/-- These calls depend only on decoded instruction fields. The BTI
prefix has its own register reads. -/
def callBody {F : Type} (call : F → Call Unit) : BtiStep.ExecSpec F where
  prog := fun fields => .call (fun _ => call fields) (fun _ => .done)
  reads := BtiStep.btiReads
  prog_reads := fun _ => .call (fun _ _ _ => rfl) (fun _ => .done)
  bti_reads := fun _ h => h

/-- Some instructions perform a typed access check before the
instruction-specific call. A trap from the first call aborts the program. -/
def beforeCall {F : Type} (call : F → Call Unit) (body : BtiStep.ExecSpec F) :
    BtiStep.ExecSpec F where
  prog := fun fields => .call (fun _ => call fields) (fun _ => body.prog fields)
  reads := body.reads
  prog_reads := fun fields => .call (fun _ _ _ => rfl) (fun _ => body.prog_reads fields)
  bti_reads := body.bti_reads

/-- BRK marks the instruction BTI-compatible before the end-of-decode
check when FEAT_BTI is enabled. -/
def markCompatible (bti : Bool) (body : Prog) : Prog :=
  if bti then
    .setRegs (fun _ => Register.BTypeCompatible.set true) [.field .BTypeCompatible]
      (fun _ _ => rfl) body
  else body

/-- The low two DMB option bits select read/write/all. The reserved
low two zero bits request a full-system barrier in the frozen model. -/
def dmbParts (crm : BitVec 4) : MBReqDomain × MBReqTypes :=
  let domain := match crm.extractLsb' 2 2 with
    | 0#2 => .MBReqDomain_OuterShareable
    | 1#2 => .MBReqDomain_Nonshareable
    | 2#2 => .MBReqDomain_InnerShareable
    | _ => .MBReqDomain_FullSystem
  match crm.extractLsb' 0 2 with
  | 0#2 => (.MBReqDomain_FullSystem, .MBReqTypes_All)
  | 1#2 => (domain, .MBReqTypes_Reads)
  | 2#2 => (domain, .MBReqTypes_Writes)
  | _ => (domain, .MBReqTypes_All)

def dmbCall (crm : BitVec 4) : Call Unit :=
  let (domain, types) := dmbParts crm
  .barrier (.Barrier_DMB ⟨domain, types, false⟩)

end IsaWitness.Std.Forms.System
