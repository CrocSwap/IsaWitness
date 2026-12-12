/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.Ld1bBrSPReady
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.ActiveSPSelect
public import IsaWitness.Chip.GB10.Ld1bBrActiveSelect
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Chip.GB10.Ld1bBrSPCut
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bBrSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak

open IsaWitness.Std.Cycle
/-- With at least one active byte, SP alignment faults before any data access,
independently of the index in X0. -/
public theorem registered_active_sp (m : BitVec 16) (b : BitVec 64)
    (active : Mask.anyActive m 8 = true) :
    let s := start m b
    s.regs.SP_EL0 = 1#64 ∧ s.regs.SP_EL0 ≠ Align_bits s.regs.SP_EL0 16 ∧
    (decoder Empty).select query = some ld1bBrKey ∧
    ∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e query.word s ∧
      Effects e.program ∧ census ld1bBrKey e ∧ draws ld1bBrKey e ∧ encProgs ld1bBrKey e ∧
      ∃ x, e.program.encode x = 0xa40043e0#32 ∧
      ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∃ t : State, t.events = s.events ∧ dataVATraceV3 (eventDelta s t) = [] ∧
        (∃ u, u.regs = (dispatched m b).regs ∧ u.events = s.events ∧
          LdstKit.spBad u.regs = true ∧
          AArch64_SPAlignmentFault () u = .error (.User (.Error_ExceptionTaken ())) t ∧
          ExceptionOutcomeFrom [] .alignment u t) ∧
        ∀ (real : Type) [SailReal real],
          (c.prog real x).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
          ∀ pc : Int, (__DecodeA64 (real := real) pc query.word : SailM Unit) s =
            .error (.User (.Error_ExceptionTaken ())) t := by
  have sel : (decoder Empty).select query = some ld1bBrKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨k,hk,e,hit,result,effects,hc,hd,he⟩ := run_registered query (query_ready m b)
  have ke := Option.some.inj (hk.symm.trans sel)
  subst k
  have heq : e = ⟨ld1bBr,ld1bBrProgram⟩ :=
    Option.some.inj (hit.symm.trans (lookup_ld1bBr (base := fun _ => none) (R := Empty) bundle))
  have law : e.program.lawful = false := by rw [heq]; rfl
  refine ⟨rfl,(by change 1#64 ≠ Align_bits 1#64 16; decide +kernel),sel,e,hit,result,effects,hc,hd,he,?_⟩
  obtain ⟨x,enc,_,c,hcase,ctx,step⟩ := result
  obtain ⟨v,idle,fetch,vr,ve,go⟩ := active_select m b active
  have bad : LdstKit.spBad v.regs = true := by rw [vr,sp_bad]
  obtain ⟨t,ok,ev,u,ur,_,ue,taken,receipt⟩ :=
    ActiveSP.select_fault (s := v) m b 1899 (some 123) vr bad idle fetch
  have log := ev.trans ve
  refine ⟨x,enc,c,hcase,ctx,t,log,?_,⟨u,ur.trans vr,ue.trans ve,
    ur.symm ▸ bad,taken,receipt⟩,?_⟩
  · simp [eventDelta, log, dataVATraceV3_nil]
  intro real _
  have hr (pc : Int) := (go real pc).trans ok
  exact ⟨(step real (fun h => by rw [law] at h; cases h) 0).symm.trans (hr 0),hr⟩

theorem active_sat :
    ∃ (m : BitVec 16) (b : BitVec 64) (t : State), Mask.anyActive m 8 = true ∧
      t.events = (start m b).events ∧ ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) (start m b) =
          .error (.User (.Error_ExceptionTaken ())) t := by
  have a : Mask.anyActive 1#16 8 = true := by decide +kernel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,ev,_,_,go⟩ := registered_active_sp 1 0 a
  exact ⟨1,0,t,a,ev,fun real _ => (go real).2⟩

end IsaWitness.Chip.GB10.Ld1bBrSP
