/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Std.Kit.Core.ObservationFrame

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

private noncomputable abbrev pre : State := vheWitness (-1)

public def entryWitnessRecord : ExceptionRecord :=
  { (default : ExceptionRecord) with exceptype := .Exception_SupervisorCall, NS := 1#1 }

private theorem target :
    AArch64_TakeException 2#2 entryWitnessRecord 4#64 0 (vheWitness (-1)) =
      .error (.User (.Error_ExceptionTaken ()))
        (stateOf (AArch64_TakeException 2#2 entryWitnessRecord 4#64 0 (vheWitness (-1)))) := rfl

public theorem entryWitness_target :
    AArch64_TakeException 2#2 entryWitnessRecord 4#64 0 (vheWitness (-1)) =
      .error (.User (.Error_ExceptionTaken ()))
        (stateOf (AArch64_TakeException 2#2 entryWitnessRecord 4#64 0 (vheWitness (-1)))) := target

public theorem entryWitness_ctx : Iesb.EntryCtx 2#2 (vheWitness (-1)) where
  haveEL := rfl
  targetA64 := ⟨stateOf (ELUsingAArch32 2#2 pre), rfl, rfl, rfl, rfl, rfl⟩
  notBelow := by decide
  el_ne0 := by decide
  fromA64 := rfl
  notHalted := rfl
  noTx := Or.inl rfl
  secState := ⟨.SS_NonSecure, stateOf (SecurityStateAtEL 2#2 pre), rfl, rfl, rfl, rfl, rfl⟩

public theorem entryWitness_quiet : CatchQuiet (vheWitness (-1)) := rfl

public theorem entryWitness_iesbLive : _get_SCTLRType_IESB (Register.SCTLR_EL2.get (vheWitness (-1)).regs) = 1#1 := rfl

private noncomputable def valueOf {α : Type} [Inhabited α] (action : SailM α) (s : State) : α :=
  match action s with
  | .ok v _ => v
  | .error _ _ => default

-- The recorded query values are checked against the model below.
public def entryWitnessQueries : EntryQ where
  psr := 0#64
  nvAdj := false
  bti := true
  pan := true
  uao := true
  ssbs := true
  mte := true
  nmi := false
  gcs := false
  exlocken := false
  lower32 := false
  panSet := true
  sctlr := 144115429474097437#64
  vbar := 0#64
  pc := 1024#64
  ec := 21
  il := 1#1
  nv2 := false

private theorem queryD_check {α : Type} [Inhabited α] (x : SailM α) (s : State)
    (h : x s = .ok (valueOf x s) (stateOf (x s)))
    (hr : (stateOf (x s)).regs = s.regs) (hm : (stateOf (x s)).mem = s.mem)
    (ht : (stateOf (x s)).tags = s.tags) (he : (stateOf (x s)).events = s.events) :
    QueryD x s (valueOf x s) :=
  ⟨_, h, hr, hm, ht, he⟩

public theorem entryWitness_reads : entryWitnessQueries.Reads 2#2 entryWitnessRecord 0 (vheWitness (-1)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact queryD_check _ _ rfl rfl rfl rfl rfl
  · exact queryD_check _ _ rfl rfl rfl rfl rfl
  · intro _
    exact queryD_check _ _ rfl rfl rfl rfl rfl
  · exact queryD_check _ _ rfl rfl rfl rfl rfl
  · exact queryD_check _ _ rfl rfl rfl rfl rfl
  · intro _
    exact queryD_check _ _ rfl rfl rfl rfl rfl
  · intro _ he
    cases he
  · exact queryD_check _ _ rfl rfl rfl rfl rfl
  · exact queryD_check _ _ rfl rfl rfl rfl rfl

end IsaWitness.Chip.GB10
