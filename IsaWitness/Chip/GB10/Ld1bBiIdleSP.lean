/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.Ld1bBiSPReady
public import IsaWitness.Chip.GB10.Ld1bEmptyLoad
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Chip.GB10.Ld1bBiSPGate
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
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
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bBiSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak

private theorem mask_value (m : BitVec 16) (b : BitVec 64) :
    pValue (pg fields) 16 (dispatched m b).regs = m := by
  have get : (dispatched m b).regs._P[pg fields] = m.zeroExtend 256 := by
    change (CntbRegistry.start.regs._P.set (0 : Fin 16) (m.zeroExtend 256))[0] = _
    simp
  unfold pValue
  rw [get]
  change Sail.BitVec.castWidth (Sail.BitVec.extractLsb (m.zeroExtend 256) 15 0) = m
  simp [Sail.BitVec.castWidth,Sail.BitVec.extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb] <;> omega

private theorem decoded_empty (b : BitVec 64) :
    ∃ z : State, z.events = (start 0 b).events ∧ z.regs._Z[0].extractLsb' 0 128 = 0#128 ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start 0 b) = .ok () z := by
  let m := 0#16
  obtain ⟨s,sr,sm,se,so,go⟩ := to_finish m b
  let t := bumpState 6140 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6141 r
  let d := bumpState 6142 i
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have ms := bumps_mem ks t
  have mu := bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6140 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits 128) trivial (nextLabel 6141 r) i
  obtain ⟨data,hd⟩ := undef_pure (.bits 8) trivial (nextLabel 6142 i) d
  let acc := Mem.accSVEV2 .MemOp_LOAD false true false (Mem.adDraw d) d.regs
  obtain ⟨z, ok, ev, zero⟩ := Ld1bRegistry.empty_load (bumpState 514 u) (address 0 16 orig) acc data init
  refine ⟨z,ev.trans (mu.2.trans (ms.2.trans se)),zero,?_⟩
  intro real _ pc
  refine (go real pc).trans ?_
  have mask : pValue (pg fields) 16 t.regs = m := by
    change pValue (pg fields) 16 s.regs = m
    rw [sr,mask_value]
  unfold finish
  rw [Prog.run_choose,ho]
  change (readSized (pValue (pg fields) 16) (fun v => .choose 6141 (.bits 128)
    (fun j => .choose 6142 (.bits 8) (fun k => access fields v j k orig)))).run t = _
  rw [Bytes.readSized_run,mask,Prog.run_choose]
  simp only [i, r, ks] at hi
  rw [hi]
  change (Prog.choose 6142 (.bits 8) _).run i = _
  rw [Prog.run_choose,hd]
  change (access fields m init data orig).run d = _
  rw [access,Mem.accSVEProgV2_run]
  have off : Mask.anyActive m 8 = false := by unfold m; decide
  have ou : u.choiceState.1 = (default : State).choiceState.1 :=
    (IdleSP.bumps_oracle (Mem.accVectorSites d.regs) (bumpState 769 d)).trans
      ((IdleSP.bumps_oracle ks t).trans so)
  rw [off,show fields.rn = 31#5 from rfl]
  rw [IdleSP.skip_check u ou]
  exact ok

/-- All lanes inactive. Z0 is cleared at VL=128 and even the raw event log is unchanged. -/
public theorem registered_idle_sp (b : BitVec 64) :
    let s := start 0#16 b
    s.regs.SP_EL0 ≠ Align_bits s.regs.SP_EL0 16 ∧
    (decoder Empty).select query = some ld1bBiKey ∧
    ∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e query.word s ∧
      Effects e.program ∧ census ld1bBiKey e ∧ draws ld1bBiKey e ∧ encProgs ld1bBiKey e ∧
      ∃ x, e.program.encode x = 0xa400a3e0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, t.events = s.events ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        t.regs._Z[0].extractLsb' 0 128 = 0#128 ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .ok () t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) s =
            .ok () t := by
  have sel : (decoder Empty).select query = some ld1bBiKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready 0#16 b)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨ld1bBi,ld1bBiProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBi (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨(misaligned 0 b).2,sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,hcase,ctx,step⟩ := result
  obtain ⟨t,ev,zero,hr⟩ := decoded_empty b
  refine ⟨x,enc,c,hcase,ctx,t,ev,?_,zero,?_⟩
  · simp [eventDelta, ev, dataVATraceV3_nil]
  intro real _
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr real 0),hr real⟩

end IsaWitness.Chip.GB10.Ld1bBiSP
