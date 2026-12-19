/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureTargets
public import IsaWitness.Cycle.Proof.User.Lanes.LaneAgree
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `structureTargets`, `formsStructureLoads`, `StructureEntry` (D1048) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

def memoryLane (size : BitVec 2) : StructureLaneSize :=
  if size == 0#2 then .byte
  else if size == 1#2 then .half
  else if size == 2#2 then .word
  else .double

def memorySize (q : BitVec 1) (size : BitVec 2) : StructureSize :=
  ⟨q == 1#1, memoryLane size⟩

def multipleShape (opc : BitVec 4) : Option StructureShape :=
  if opc == 0#4 then some ⟨1, 4, by decide, by decide⟩
  else if opc == 2#4 then some ⟨4, 1, by decide, by decide⟩
  else if opc == 4#4 then some ⟨1, 3, by decide, by decide⟩
  else if opc == 6#4 then some ⟨3, 1, by decide, by decide⟩
  else if opc == 7#4 then some ⟨1, 1, by decide, by decide⟩
  else if opc == 8#4 then some ⟨1, 2, by decide, by decide⟩
  else if opc == 10#4 then some ⟨2, 1, by decide, by decide⟩
  else none

def multipleFormat (opc : BitVec 4) (size : BitVec 2) (q : BitVec 1) : Option StructureShape :=
  (multipleShape opc).bind fun shape =>
    if (size +++ q == 6#3) && shape.registers != 1 then none else some shape

/-- Destination order, including repetitions, for a structure load word. -/
def structureTargets (w : BitVec 32) : List (Fin 32) :=
  let rt := targetReg (w.extractLsb' 0 5)
  if w.getLsbD 24 then
    laneTargets ((if w.getLsbD 13 then 3 else 1) + (if w.getLsbD 21 then 1 else 0)) rt
  else
    let sz := w.extractLsb' 10 2
    let q := w.extractLsb' 30 1
    match multipleFormat (w.extractLsb' 12 4) sz q with
    | none => []
    | some shape => multipleTargets (memorySize q sz) shape rt 0 shape.repeats

/-- All 24 SIMD structure load forms (8 multiple + 16 single-lane/replicate). -/
def formsStructureLoads : List Form :=
  [ .ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
  , .ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
  , .ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
  , .ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
  , .ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
  , .ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
  , .ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
  , .ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
  , .ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
  , .ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
  , .ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb
  , .ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc
  , .ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
  , .ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
  , .ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb
  , .ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc
  , .ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
  , .ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
  , .ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb
  , .ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc
  , .ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
  , .ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
  , .ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb
  , .ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc
  ]

/-- The non-system exception that permits a partial vector update (v10 `StructureEntry`). -/
def StructureEntry (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  Boundary.cycleSvcWord s = none ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
  ∃ f x dr w r u, ∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
    ReachExec s f x dr w ∧ ExecForm real inv w x r d cs ∧ d.form ∈ formsStructureLoads ∧
    (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
    u.regs.PSTATE.EL ≠ 0#2 ∧ SyncEnd u t ∧ projRegs t = projRegs u ∧
    LaneFault (structureTargets w) (projRegs s) u

end IsaWitness.Cycle.Proof.User.Lanes
