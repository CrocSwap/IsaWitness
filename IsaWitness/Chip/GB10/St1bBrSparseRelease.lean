/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrExactQuery
public import IsaWitness.Chip.GB10.St1bBrActiveCut
import all IsaWitness.Chip.GB10.St1bBrActiveCut
import all IsaWitness.Chip.GB10.St1bBrSparseGate
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Chip.GB10.St1bBrRegistry
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open Forms.Sve Forms.Sve.Bytes Forms.Sve.St1bBr RegistryV2 RegistryV2.Sve SimdLength
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1800000
set_option autoImplicit false

namespace Sparse

/-- For any nonempty P0 and X0, reduce the full selected decoder to its
byte walk at the doubled base, preserving the concrete mapped page. -/
public theorem selected_walk (m : BitVec 16) (b : BitVec 64) (act : Mask.anyActive m 8 = true)
    (go : ∀ (u : State) (seed : AccessDescriptor),
      u.regs = Ld1bRegistry.regsAt m b 2095 (some 0xab) CntbRegistry.start.regs →
      u.mem = (start m b).mem →
      let walk := Bytes.store m 0xab#128 8 16 (address (b,b))
        (Mem.accSVEV2 .MemOp_STORE false true true seed u.regs)
      DecoderOutcome walk.run u ∧ CntdTerminal walk.run u) :
    let s := start m b
    (decoder Empty).select query = some st1bBrKey ∧
    Ready st1bBr s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (lengthAt s.regs).toNat = 128 ∧ Mask.anyActive (pValue (pg fields) 16 s.regs) (width fields) = true ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e query.word s) ∧
    ∀ (real : Type) [SailReal real],
      DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  intro s
  have sel : (decoder Empty).select query = some st1bBrKey := pattern_first masks_separated row_mem row_active
  have r := ready m b
  have enc : ThisInstrA64 s.regs := thisInstrA64_iff.2 rfl
  have mt : MatchesChipFull gb10 s.regs := (vheWitnessMatches (-1)).full
  have hr : s.regs = Ld1bRegistry.regsAt m b (-1) (some 0xab) CntbRegistry.start.regs := by
    change s.regs = Register.SEE.set (-1) s.regs
    simp only [Register.SEE,Regs.ref_Int]
    have bank : s.regs.bank_Int.set Bank_Int.SEE (-1) = s.regs.bank_Int := by
      funext k
      by_cases h : k = .SEE
      · subst k
        rfl
      · simp [h]
    rw [bank]
  have phase := (Ld1bRegistry.inv_setup m b (-1) (some 0xab) hr []).1.1.1
  have vl : (lengthAt s.regs).toNat = 128 := by
    change (lengthAt (start 1 2047).regs).toNat = 128
    decide +kernel
  have mask : pValue (pg fields) 16 s.regs = m := mask_value m b
  refine ⟨sel,r,phase,enc,mt,vl,by rw [mask]; exact act,(sve_selected_word query st1bBr row_mem sel r).2,?_⟩
  intro real _
  refine (gb10_st1bBr_exact_query (real := real) query fields s encoding sel r phase enc mt ?_).2.2
  intro _ _ _ t u seed ht tm _ _ _ hu um _ _
  have hr' : u.regs = Ld1bRegistry.regsAt m b 2095 (some 0xab) CntbRegistry.start.regs := hu.trans ht
  have hb : Bytes.base fields.rn t.regs = b := by
    rw [ht]
    change ((CntbRegistry.start.regs.gpr.set 0 b)[0]?).getD 0 = b
    simp
  have ho : offset fields.rm t.regs = b := hb
  have hz : zValue (zt fields) 128 t.regs = 0xab#128 := by
    rw [ht]
    change zValue (zt fields) 128 (dispatched 1 2047).regs = _
    decide +kernel
  have hp : pValue (pg fields) 16 t.regs = m := by rw [ht]; exact mask
  rw [vl]
  dsimp only
  have hp16 : pValue (pg fields) (Sail.Int.toNatChecked (Int.ediv (128 : Nat) 8)) t.regs = m := hp
  rw [hp16,hz,hb,ho,←hu]
  exact go u seed hr' (um.trans tm)

end Sparse
end IsaWitness.Chip.GB10.St1bBrRegistry
