/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Write.Predicate
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
public import IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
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

private theorem empty_finish (s : State) (oracle : s.choiceState.1 = (default : State).choiceState.1) (hp : pValue (pg fields) 16 s.regs = 0#16) :
    ∃ u : State, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (finish fields 128).run s = .ok () u := by
  let t := bumpState 6698 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let d := bumpState 6699 r
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ms := Ld1bRegistry.bumps_mem ks t
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6698 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits 128) trivial (nextLabel 6699 r) d
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have ur : u.regs = d.regs := BtiStep.bumpsState_regs _ _
  have mu := Ld1bRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  refine ⟨bumpState 514 u, ur.trans dr, mu.1.trans ms.1, mu.2.trans ms.2, ?_⟩
  have mask : pValue (pg fields) 16 t.regs = 0#16 := by
    change pValue (pg fields) 16 s.regs = _
    exact hp
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg fields) 16) (fun v => .choose 6699 (.bits 128)
    (fun j => access fields v j orig))).run t = _
  rw [Bytes.readSized_run,mask,Prog.run_choose]
  simp only [d, r, ks] at hi
  rw [hi]
  change (access fields 0#16 init orig).run d = _
  rw [access,Mem.accSVEProgV2_run]
  have off : Mask.anyActive 0#16 (width fields) = false := by decide
  have ou : u.choiceState.1 = (default : State).choiceState.1 :=
    (IdleSP.bumps_oracle (Mem.accVectorSites d.regs) (bumpState 769 d)).trans
      ((IdleSP.bumps_oracle ks t).trans oracle)
  rw [off, show fields.rn = 31#5 by rfl, IdleSP.skip_check u ou]
  let acc := Mem.accSVEV2 .MemOp_STORE false true false (Mem.adDraw d) d.regs
  change (store 0#16 init 8 16 (address 0 16 orig) acc).run (bumpState 514 u) = _
  apply (store_completed ..).mpr
  rw [show ((List.range' 0 16).filter fun (i : Nat) => Mask.active 0#16 (8 : Nat) i) = [] by decide]
  exact .nil _

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
/-- A store with no active lanes leaves memory and the raw event log unchanged. Only SEE changes in the register file. -/
public theorem registered_idle_sp :
    ∃ (q : Query) (s : State), q.word = 0xe400e3e0#32 ∧ q.floor = -1 ∧
    s.regs.SP_EL0 = 1#64 ∧ s.regs.SP_EL0 ≠ Align_bits s.regs.SP_EL0 16 ∧ s.regs._P[0] = 0#256 ∧
    (decoder Empty).select q = some st1bBiKey ∧
    ∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s ∧
      Effects e.program ∧ census st1bBiKey e ∧ draws st1bBiKey e ∧ encProgs st1bBiKey e ∧
      ∃ x, e.program.encode x = 0xe400e3e0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, t.regs = Register.SEE.set 2148 s.regs ∧ t.mem = s.mem ∧
        t.events = s.events ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .ok () t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
            .ok () t := by
  have sel : (decoder Empty).select query = some st1bBiKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 0 0)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨st1bBi,st1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_st1bBi (base := fun _ => none) (R := Empty) bundle))
  subst e
  refine ⟨query,start 0 0,rfl,rfl,(misaligned 0 0).1,(misaligned 0 0).2,by decide +kernel,
    sel,_,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,uniq,c,hcase,ctx,step⟩ := result
  have ex := uniq fields encoding
  subst x
  obtain ⟨s,sr,sm,se,oracle,go⟩ := to_finish 0 0
  have hp : pValue (pg fields) 16 s.regs = 0#16 := by rw [sr]; decide +kernel
  obtain ⟨t,tr,tm,te,ok⟩ := empty_finish s oracle hp
  have ev := te.trans se
  refine ⟨fields,encoding,c,hcase,ctx,t,tr.trans sr,tm.trans sm,ev,?_,?_⟩
  · simp [eventDelta,ev,dataVATraceV3_nil]
  intro real _
  have runs : (c.prog real fields).run (start 0 0) = .ok () t := by
    change c ∈ EodCases.cases body st1bBi.seeIndex [] at hcase
    rcases List.mem_cons.mp hcase with rfl | tail
    · exact (go false).trans ok
    · obtain rfl := List.mem_singleton.mp tail
      exact (go true).trans ok
  exact ⟨runs,fun pc => (step real (fun h => by cases h) pc).trans runs⟩

end IsaWitness.Chip.GB10.St1bBiSP
