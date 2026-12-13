/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.GcsPop
import IsaWitness.ModelIface.Arch.Memory.Defs.GcsPop

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Return-record load, successful branch configuration, and EL0 GCSPR update. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Memory

set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Shim.IsaWitness.Std.Memory.config_occ" in
source_success_projection_frame loadGcsConfigFrame :
  (fun (v : BitVec 64) (kind : GCSInstruction) => LoadCheckGCSRecord v kind) using callConfig

theorem gcsPop_run (v : BitVec 64) (kind : GCSInstruction) (s : State) :
    (Call.mem (.gcsPop v kind)).run s = LoadCheckGCSRecord v kind s := rfl

private theorem advanceEl0Gcs_frames :
    Footprint.Frames [.bBitVec_64 .GCSPR_EL0] advanceEl0GcsRegs := by
  intro r
  simp only [advanceEl0GcsRegs, Footprint.restore, List.foldl, Loc.copy, Register.GCSPR_EL0,
    Regs.ref_BitVec_64, RegMap.set_set_same, UserView.LocAlg.regmap_set_self]

omit hMF in
def advanceEl0Gcs (k : Prog) : Prog :=
  .bump 1759 <| .setRegs (fun _ => advanceEl0GcsRegs) [.bBitVec_64 .GCSPR_EL0] k

theorem advanceEl0Gcs_reads {ls : List Loc} {k : Prog} (hasPtr : Loc.bBitVec_64 .GCSPR_EL0 ∈ ls)
    (kReads : k.Reads ls) : (advanceEl0Gcs k).Reads ls := by
  apply Prog.Reads.bump
  apply Prog.Reads.setRegs
  · intro s t r r' _ h l hm
    simp only [List.mem_singleton] at hm
    subst l
    have same := agree_b64 h .GCSPR_EL0 hasPtr
    simp [advanceEl0GcsRegs, el0GcsPtr, Loc.copy, Register.GCSPR_EL0, Regs.ref_BitVec_64, same,
      RegMap.set_set_same]
  · exact kReads

theorem advanceGcsPointer_run (s : State) (hEL : s.regs.PSTATE.EL = EL0) :
    advanceGcsPointer s =
      .ok () { (bumpState 1759 s) with regs := advanceEl0GcsRegs s.regs } := by
  simp (config := {decide := true}) only [advanceGcsPointer, GetCurrentGCSPointer,
      SetCurrentGCSPointer,
    bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, PreSail.readReg_apply, PreSail.writeReg_apply,
    Register.PSTATE_get, Regime.bump_regs, hEL, ↓reduceIte,
    pure, EStateM.pure, el0GcsPtr, advanceEl0GcsRegs]

end IsaWitness.Std.Memory
