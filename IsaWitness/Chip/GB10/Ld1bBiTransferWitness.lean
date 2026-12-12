/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Chip.GB10.Ld1bMappedRead
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveCrossFaultSat
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View

public import IsaWitness.Chip.GB10.PtrueFinishOutcome
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

namespace IsaWitness.Chip.GB10.Ld1bRegistry
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength


open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW

/-- The concrete selected word has one active byte at a mapped virtual address. -/
public theorem transfer_witness :
    let s := start 1 0
    let x := fields
    let n := predicateSize (lengthAt s.regs).toNat
    (decoder Empty).select query = some ld1bBiKey ∧ encode x = query.word ∧
    Ready ld1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (lengthAt s.regs).toNat = 128 ∧ x.rn.toNat ≠ 31 ∧
    pValue (pg x) n s.regs = 1 ∧ Forms.Sve.Mask.anyActive (pValue (pg x) n s.regs) 8 = true ∧
    address x.imm4.toInt n (Forms.Sve.Bytes.base x.rn s.regs) 0 = 0#64 ∧
    ∃ c, cfgAt s 0#64 = some c ∧ okResult (translate c (memOf s) readAccess 0#64) =
      some (0x20000, none) := by
  let s := start 1 0
  have hr : s.regs = regsAt 1 0 (-1) none CntbRegistry.start.regs := by
    change s.regs = Register.SEE.set (-1) s.regs
    simp only [Register.SEE,Regs.ref_Int]
    have bank : s.regs.bank_Int.set Bank_Int.SEE (-1) = s.regs.bank_Int := by
      funext k
      by_cases h : k = .SEE
      · subst k
        rfl
      · simp [h]
    rw [bank]
  have phase : CycleExecReady s := (inv_setup 1 0 (-1) none hr []).1.1.1
  have vl : (lengthAt s.regs).toNat = 128 := by decide +kernel
  have cfg := (cfg_setup 1 0 (-1) none hr 0#64).trans (CntbRegistry.same_cfg _)
  refine ⟨pattern_first masks_separated row_mem row_active,encoding,ready 1 0,phase,
    thisInstrA64_iff.2 rfl,(vheWitnessMatches (-1)).full,vl,by decide +kernel,?_,?_,?_,
    wCfg,cfg.trans cfg_eq,mapped⟩
  all_goals rw [vl]
  all_goals decide +kernel

end IsaWitness.Chip.GB10.Ld1bRegistry
