/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrReadPhase
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem mapped_transfer (b : BitVec 64) (u : State)
    (hr : u.regs = Register.SEE.set ld1bBr.seeIndex (start 1 b).regs)
    (hm : u.mem = (start 1 b).mem) (a : Int → BitVec 64) (addr : a 0 = 0#64)
    (seed : AccessDescriptor) (data : BitVec 8) (init : BitVec 128) :
    let acc := Mem.accSVEV2 .MemOp_LOAD false true true seed (start 1 b).regs
    let action := (load 1#16 0 16 a acc data init).run
    DecoderOutcome action u ∧ CntdTerminal action u := by
  let s := start 1 b
  let acc := Mem.accSVEV2 .MemOp_LOAD false true true seed s.regs
  have q : SveByteReadQ u 1 acc := by
    have h := sveByteReadQ_accSVEV2 u false true true seed
    rw [hr] at h
    exact h
  obtain ⟨v,t,ok,_⟩ := Ld1bRegistry.mapped_offset 1 b 1899 (some 123) hr hm q
  have good := read_phase b u hr hm 0#64 acc q
  rw [ok] at good
  have live := ((runOK2_ok _ _).mp good).1.1.1
  obtain ⟨w,ran,next⟩ := single_phase a addr ok live data init
  dsimp only
  refine ⟨cycleDecodeOutcome_of_ok ran next,⟨noME_of_ok ran,?_⟩,?_⟩
  · rw [ran]; trivial
  · intro _
    rw [ran]
    exact ((cycleExecReady_iff w).1 next).1.btt

public theorem active_sat :
    let b := 0x8000000000000000#64
    let s := start 1 b
    (decoder Empty).select query = some ld1bBrKey ∧ Ready ld1bBr s ∧ CycleExecReady s ∧
    ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (SimdLength.lengthAt s.regs).toNat = 128 ∧ fields.rm ≠ 31#5 ∧ fields.rn.toNat ≠ 31 ∧
    Mask.anyActive (pValue (pg fields) 16 s.regs) 8 = true ∧
    address (base fields.rn s.regs, offset fields.rm s.regs) 0 = 0#64 ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e query.word s) ∧
    ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  let b := 0x8000000000000000#64
  let s := start 1 b
  obtain ⟨sel,eq,r,phase,enc,mt,vl,rm,rn,pm,active,addr,_⟩ := transfer_witness
  refine ⟨sel,r,phase,enc,mt,vl,rm,rn,active,addr,registered_indexed.2.imp (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  intro real _
  refine (gb10_ld1bBr_exact_query (real := real) query fields s eq sel r phase enc mt ?_).2.2
  dsimp only
  rw [vl]
  intro _ _ _ u hr hm _ _ seed data init
  have pmS : pValue (pg fields) 16 s.regs = 1#16 := pm
  change DecoderOutcome (load (pValue (pg fields) 16 s.regs) 0 16 _ _ data init).run u ∧
    CntdTerminal (load (pValue (pg fields) 16 s.regs) 0 16 _ _ data init).run u
  rw [pmS]
  exact mapped_transfer b u hr hm _ addr seed data init

end IsaWitness.Chip.GB10.Ld1bBrRegistry
