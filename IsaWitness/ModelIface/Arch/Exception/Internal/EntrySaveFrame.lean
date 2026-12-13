/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryFps
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Arch.Exception.Internal.A64Tail
import IsaWitness.ModelIface.Arch.Exception.Internal.MzKeep
import IsaWitness.ModelIface.Core.Tools.FootprintProjection
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

omit hMF in
private abbrev saveProj (el : BitVec 2) (s : State) := (saveFootprint el).restore default s.regs

private theorem saveDisjoint (el : BitVec 2) (h : el ≠ 0#2) :
    (saveFootprint el).Pairwise Disj := by
  unfold Disj
  rcases el_cases el h with rfl | rfl | rfl <;> decide

omit hMF in
private noncomputable def setEntryPstate (el : BitVec 2) : SailM Unit := do
  let p ← readReg Register.PSTATE
  writeReg Register.PSTATE { p with EL := el, nRW := 0#1, SP := 1#1 }

private theorem pstate_entry_save (el : BitVec 2) : Preserves (saveProj el) (setEntryPstate el) :=
    by
  intro s
  change (saveFootprint el).restore default
    { s.regs with PSTATE := { s.regs.PSTATE with EL := el, nRW := 0#1, SP := 1#1 } } = saveProj el s
  simp only [saveProj, saveFootprint, Footprint.restore, List.foldl_cons, List.foldl_nil,
    Loc.copy, PField.get, PField.set]

private theorem usingAArch32_save (el : BitVec 2) : Preserves (saveProj el) (UsingAArch32 ()) :=
  fun s => by rw [usingAArch32_stateOf]

omit hMF in
private noncomputable def saveAt (el : BitVec 2) (ret spsr : BitVec 64) : SailM Unit := do
  writeReg (Regs.ref_BitVec_64 (spsrOf el)) spsr
  writeReg (Regs.ref_BitVec_64 (elrOf el)) ret

private theorem saveAt_frame (el : BitVec 2) (hne : el ≠ 0#2) (ret spsr : BitVec 64) :
    Preserves (saveProj el) (saveAt el ret spsr) := by
  have hS : Loc.bBitVec_64 (spsrOf el) ∈ saveFootprint el := by simp [saveFootprint]
  have hE : Loc.bBitVec_64 (elrOf el) ∈ saveFootprint el := by simp [saveFootprint]
  have hd := saveDisjoint el hne
  unfold saveAt
  exact bind_preserves (saveProj el) _ _ (write_b64_frame hd _ spsr hS) fun _ =>
      write_b64_frame hd _ ret hE

private theorem tail5_eq_saveAt (el : BitVec 2) (hne : el ≠ 0#2) (ret spsr : BitVec 64) (s : State)
    :
    tail5 el ret spsr s =
      (setEntryPstate el >>= fun _ => UsingAArch32 () >>= fun _ => saveAt el ret spsr) s := by
  rcases el_cases el hne with rfl | rfl | rfl
  · rw [tail5_at1, tail5At1_split]
    rfl
  · rw [tail5_at2, tail5At2_split]
    rfl
  · rw [tail5_at3, tail5At3_split]
    rfl

private theorem tail5_save (el : BitVec 2) (hne : el ≠ 0#2) (ret spsr : BitVec 64) :
    Preserves (fun s : State => (saveFootprint el).restore default s.regs) (tail5 el ret spsr) :=
  preserves_of_eq (tail5_eq_saveAt el hne ret spsr) <|
    bind_preserves (saveProj el) _ _ (pstate_entry_save el) fun _ =>
      bind_preserves (saveProj el) _ _ (usingAArch32_save el) fun _ => saveAt_frame el hne ret spsr

omit hMF in
private def eraseExlock (s : State) : Regs :=
  { s.regs with PSTATE := { s.regs.PSTATE with EXLOCK := 0#1 } }

source_projection_frame gcs5_eraseExlock : fun (el : BitVec 2) => gcs5 el using eraseExlock

private theorem saveProj_eraseExlock (el : BitVec 2) (s : State) :
    (saveFootprint el).restore default (eraseExlock s) = saveProj el s := by
  simp only [saveProj, saveFootprint, eraseExlock]
  footprint_frame_ext

private theorem gcs5_save (el : BitVec 2) : Preserves (fun s : State =>
    (saveFootprint el).restore default s.regs) (gcs5 el) := by
  intro s
  change saveProj el (stateOf (gcs5 el s)) = saveProj el s
  rw [← saveProj_eraseExlock, ← saveProj_eraseExlock]
  exact congrArg ((saveFootprint el).restore default) (gcs5_eraseExlock el s)


/-- Register saving and the EL/PSTATE switch preserve the registers outside the save footprint. -/
public theorem head5_save (el : BitVec 2) (hne : el ≠ 0#2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (from32 : Bool) (vo : Int) (spsr : BitVec 64) :
    Preserves (fun s : State => (saveFootprint el).restore default s.regs)
      (head5 el rec ret off false from32 vo spsr) := by
  rw [head5_split]
  exact bind_preserves (saveProj el) _ _ (gcs5_save el) fun _ => tail5_save el hne ret spsr

end IsaWitness.Std.Exception
