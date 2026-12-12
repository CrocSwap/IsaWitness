/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Write.Predicate
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
public import IsaWitness.Chip.GB10.St1bBiSPCheck
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.St1bBiSPReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Chip.GB10.St1bBiSPGate
import all IsaWitness.Std.Kit.EodCases

public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10.St1bBiSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak IsaWitness.Std.Cycle

public theorem registered_active_sp :
    ∃ (q : Query) (s : State), q.word = 0xe400e3e0#32 ∧ q.floor = -1 ∧
    s.regs.SP_EL0 = 1#64 ∧ s.regs.SP_EL0 ≠ Align_bits s.regs.SP_EL0 16 ∧ s.regs._P[0] = 1#256 ∧
    (decoder Empty).select q = some st1bBiKey ∧
    ∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s ∧
      Effects e.program ∧ census st1bBiKey e ∧ draws st1bBiKey e ∧ encProgs st1bBiKey e ∧
      ∃ x, e.program.encode x = 0xe400e3e0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, (∃ u, u.regs = Register.SEE.set 2148 s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
          LdstKit.spBad u.regs = true ∧ AArch64_SPAlignmentFault () u = .error (.User (.Error_ExceptionTaken ())) t ∧
          ExceptionOutcomeFrom [] .alignment u t) ∧
        t.events = s.events ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
            .error (.User (.Error_ExceptionTaken ())) t := by
  have sel : (decoder Empty).select query = some st1bBiKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 1 0)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨st1bBi,st1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBi (base := fun _ => none) (R := Empty) bundle))
  subst e
  refine ⟨query,start 1 0,rfl,rfl,(misaligned 1 0).1,(misaligned 1 0).2,by decide +kernel,
    sel,_,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,uniq,c,hcase,ctx,step⟩ := result
  have ex := uniq fields encoding
  subst x
  obtain ⟨v,idle,fetch,ve,vm,vr,bad,go⟩ := to_alignment
  obtain ⟨t,ok,ev,u,ur,um,ue,taken,receipt⟩ :=
    ActiveSP.select_fault 1 0 2148 none vr bad idle fetch
  have log := ev.trans ve
  refine ⟨fields,encoding,c,hcase,ctx,t,⟨u,ur.trans vr,um.trans vm,ue.trans ve,
    ur.symm ▸ bad,taken,receipt⟩,log,?_,?_⟩
  · simp [eventDelta,log,dataVATraceV3_nil]
  intro real _
  have runs : (c.prog real fields).run (start 1 0) = .error (.User (.Error_ExceptionTaken ())) t := by
    change c ∈ EodCases.cases body st1bBi.seeIndex [] at hcase
    rcases List.mem_cons.mp hcase with rfl | tail
    · exact (go false).trans ok
    · obtain rfl := List.mem_singleton.mp tail
      exact (go true).trans ok
  exact ⟨runs,fun pc => (step real (fun h => by cases h) pc).trans runs⟩

end IsaWitness.Chip.GB10.St1bBiSP
