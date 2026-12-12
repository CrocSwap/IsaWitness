/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bBrSPReady
public import IsaWitness.Chip.GB10.St1bBrSPCheck
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBrProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Chip.GB10.St1bBrSPGate
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.St1bBrSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak

open IsaWitness.Std.Cycle

/-- The active byte reaches SP alignment before the first data access. -/
public theorem registered_active_sp (b : BitVec 64) :
    let s := start 1#16 b
    s.regs.SP_EL0 ≠ Align_bits s.regs.SP_EL0 16 ∧
    (decoder Empty).select query = some st1bBrKey ∧
    ∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e query.word s ∧
      Effects e.program ∧ census st1bBrKey e ∧ draws st1bBrKey e ∧ encProgs st1bBrKey e ∧
      ∃ x, e.program.encode x = 0xe40043e0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, t.events = s.events ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        (∃ u, u.regs = (dispatched 1 b).regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
          LdstKit.spBad u.regs = true ∧
          AArch64_SPAlignmentFault () u = .error (.User (.Error_ExceptionTaken ())) t ∧
          ExceptionOutcomeFrom [] .alignment u t) ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) s =
            .error (.User (.Error_ExceptionTaken ())) t := by
  have sel : (decoder Empty).select query = some st1bBrKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 1#16 b)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨st1bBr,st1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBr (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨(misaligned 1 b).2,sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,hcase,ctx,step⟩ := result
  obtain ⟨v,idle,fetch,ve,vm,vr,bad,go⟩ := to_alignment b
  obtain ⟨t,ok,ev,u,ur,um,ue,taken,receipt⟩ :=
    ActiveSP.select_fault 1 b 2095 (some 123#2048) vr bad idle fetch
  have log := ev.trans ve
  refine ⟨x,enc,c,hcase,ctx,t,log,?_,⟨u,ur.trans vr,um.trans vm,ue.trans ve,
    ur.symm ▸ bad,taken,receipt⟩,?_⟩
  · simp [eventDelta, log, dataVATraceV3_nil]
  intro real _
  have hr (pc : Int) := (go real pc).trans ok
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr 0),hr⟩

end IsaWitness.Chip.GB10.St1bBrSP
