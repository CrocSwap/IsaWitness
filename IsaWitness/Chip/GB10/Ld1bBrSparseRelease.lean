/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrTransferWitness
import all IsaWitness.Chip.GB10.Ld1bBrActive
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

public theorem sparse_release (m : BitVec 16) (b : BitVec 64)
    (go : Mask.anyActive m 8 = true → ∀ u : State, u.regs = (dispatched m b).regs →
      u.mem = (start m b).mem → u.events = (start m b).events → CycleExecReady u →
      ∀ (acc : AccessDescriptor), SveByteReadQ u 1 acc → ∀ (data : BitVec 8) (init : BitVec 128),
        let act := (load m 0 16 (address (b,b)) acc data init).run
        DecoderOutcome act u ∧ CntdTerminal act u) :
    let s := start m b
    (decoder Empty).select query = some ld1bBrKey ∧ Ready ld1bBr s ∧ CycleExecReady s ∧
    ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e query.word s) ∧
    ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  let s := start m b
  have sel : (decoder Empty).select query = some ld1bBrKey := transfer_witness.1
  have phase : CycleExecReady s := start_phase m b
  have enc : ThisInstrA64 s.regs := thisInstrA64_iff.2 rfl
  have mt := start_matches m b
  have vl : (SimdLength.lengthAt s.regs).toNat = 128 :=
    (by decide +kernel : (SimdLength.lengthAt (start 0 0).regs).toNat = 128)
  have pm : pValue (pg fields) 16 s.regs = m := mask_value m b
  have rb : base fields.rn s.regs = b := by
    change ((CntbRegistry.start.regs.gpr.set 0 b)[0]?).getD 0 = b
    simp
  have ro : offset fields.rm s.regs = b := rb
  refine ⟨sel,ready m b,phase,enc,mt,(sve_selected_word query ld1bBr row_mem sel (ready m b)).2,?_⟩
  intro real _
  refine (gb10_ld1bBr_exact_query (real := real) query fields s encoding sel (ready m b) phase enc mt ?_).2.2
  dsimp only
  rw [vl]
  intro _ active _ u hr hm he live seed data init
  have q := sveByteReadQ_accSVEV2 u false true true seed
  rw [hr] at q
  change Mask.anyActive (pValue (pg fields) 16 s.regs) 8 = true at active
  rw [pm] at active
  change DecoderOutcome (load (pValue (pg fields) 16 s.regs) 0 16 _ _ data init).run u ∧
    CntdTerminal (load (pValue (pg fields) 16 s.regs) 0 16 _ _ data init).run u
  rw [pm,rb,ro]
  exact go active u hr hm he live _ q data init

end IsaWitness.Chip.GB10.Ld1bBrRegistry
