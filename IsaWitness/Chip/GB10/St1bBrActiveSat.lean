/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrExactQuery
public import IsaWitness.Chip.GB10.St1bBrTransferWitness
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Chip.GB10.St1bBrRegistry
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.Sve IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open Forms.Sve Forms.Sve.Bytes Forms.Sve.St1bBr RegistryV2 RegistryV2.Sve SimdLength
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1800000
set_option autoImplicit false

private theorem mapped (u : State) (seed : AccessDescriptor)
    (hr : u.regs = Ld1bRegistry.regsAt 1 2047 2095 (some 0xab) CntbRegistry.start.regs)
    (hm : u.mem = s1.mem) :
    let walk := Bytes.store 1#16 0xab#128 8 16 (address (2047,2047))
      (Mem.accSVEV2 .MemOp_STORE false true true seed u.regs)
    DecoderOutcome walk.run u ∧ CntdTerminal walk.run u := by
  have cfg (va : BitVec 64) : cfgAt u va = cfgAt s1 va :=
    (Ld1bRegistry.cfg_setup 1 2047 2095 (some 0xab) hr va).trans (CntbRegistry.same_cfg va)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  have ram := Ld1bRegistry.ram_setup 1 2047 2095 (some 0xab) hr hm
  have mem := Ld1bRegistry.mem_setup 1 2047 2095 (some 0xab) hr
  have inv := Ld1bRegistry.inv_setup 1 2047 2095 (some 0xab) hr []
  have hq := sveByteWriteQ_accSVEV2 u false true true seed
  obtain ⟨host, wb, _⟩ := sparse_controls cfg hm
  have c0 : cfgAt u 4094#64 = some wCfg :=
    (cfg _).trans ((cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have phys : memOf u = memOf s1 := by unfold memOf; rw [hm]
  obtain ⟨t, ok, _⟩ := first_store (pa := 0x20ffe) ram mem inv hq c0 (by rw [phys]; exact wrMapped) 0xab#8
  obtain ⟨after, _, _⟩ := write_step witFp ha ram mem host wb hq inv ok
  have same : t.regs = u.regs := after.2
  intro walk
  have ran : walk.run u = .ok () t := by
    apply (store_completed ..).mpr
    rw [show ((List.range' 0 16).filter fun (i : Nat) => Mask.active 1#16 (8 : Nat) i) = [0] by decide]
    exact .cons ok (.nil _)
  refine ⟨cycleDecodeOutcome_of_ok ran after.1.1.1,⟨noME_of_ok ran,by rw [ran]; trivial⟩,?_⟩
  intro h
  rw [ran]
  exact same.symm ▸ h

/-- The mapped indexed store discharges the entire exact query, including
the successful byte walk for any access descriptor seed. -/
public theorem active_sat :
    let s := {CntbRegistry.start with regs := Ld1bRegistry.regsAt 1 2047 (-1) (some 0xab) CntbRegistry.start.regs}
    (decoder Empty).select query = some st1bBrKey ∧
    Ready st1bBr s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (lengthAt s.regs).toNat = 128 ∧ Mask.anyActive (pValue (pg fields) 16 s.regs) (width fields) = true ∧
    address (base fields.rn s.regs, offset fields.rm s.regs) 0 = 4094#64 ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e query.word s) ∧
    ∀ (real : Type) [SailReal real],
      DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  intro s
  obtain ⟨sel,eq,r,phase,enc,mt,vl,_,_,_,_,_,active,addr,_⟩ := transfer_witness
  refine ⟨sel,r,phase,enc,mt,vl,active,addr,(sve_selected_word query st1bBr row_mem sel r).2,?_⟩
  intro real _
  refine (gb10_st1bBr_exact_query (real := real) query fields s eq sel r phase enc mt ?_).2.2
  intro _ _ _ t u seed ht tm _ _ _ hu um _ _
  have hr : u.regs = Ld1bRegistry.regsAt 1 2047 2095 (some 0xab) CntbRegistry.start.regs := by
    rw [hu,ht]
    simp only [s,Ld1bRegistry.regsAt,Register.SEE,Regs.ref_Int]
    congr 1
    funext k
    by_cases h : k = .SEE
    · subst k
      rfl
    · simp [h]
  have hm : u.mem = s1.mem := um.trans tm
  rw [vl,←hu]
  have final := mapped u seed hr hm
  rw [hr] at final ⊢
  exact final

end IsaWitness.Chip.GB10.St1bBrRegistry
