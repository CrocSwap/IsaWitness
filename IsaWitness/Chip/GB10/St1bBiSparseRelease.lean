/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.St1bBiSparseReads
public import IsaWitness.Chip.GB10.St1bBiExactQuery
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
public import IsaWitness.Chip.GB10.St1bBiDecodeOutcome
public import IsaWitness.Chip.GB10.SveSelectedWord
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady

import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength


open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW

private theorem reset_see (r : Regs) (old next : Int) :
    Register.SEE.set next (Register.SEE.set old r) = Register.SEE.set next r := by
  simp only [Register.SEE, Regs.ref_Int_set, RegMap.set_set_same]

@[expose] public noncomputable def st1bBiSparseState (m : BitVec 16) (b : BitVec 64) (z : BitVec 128) : State :=
  {CntbRegistry.start with regs := Ld1bRegistry.regsAt m b (-1) (some (z.zeroExtend 2048)) CntbRegistry.start.regs}

/-- The active byte walk is the only remaining premise for arbitrary P0, X0 and low Z0. -/
public theorem st1bBi_sparse_release (m : BitVec 16) (b : BitVec 64) (z : BitVec 128)
    (go : Forms.Sve.Mask.anyActive m 8 = true → ∀ (u : State) (seed : AccessDescriptor),
      u.regs = Ld1bRegistry.regsAt m b 2148 (some (z.zeroExtend 2048)) CntbRegistry.start.regs →
      u.mem = CntbRegistry.start.mem → CycleExecReady u →
      let walk := Forms.Sve.Bytes.store m z 8 16 (address 0 16 b)
        (Mem.accSVEV2 .MemOp_STORE false true true seed u.regs)
      DecoderOutcome walk.run u ∧ CntdTerminal walk.run u) :
    ∃ (q : Query) (x : Fields) (s : State),
      s = st1bBiSparseState m b z ∧ x = ⟨0,0,0,0,0⟩ ∧
      q.word = 0xe400e000#32 ∧ q.floor = -1 ∧ encode x = q.word ∧
      (decoder Empty).select q = some st1bBiKey ∧
      Ready st1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
      (lengthAt s.regs).toNat = 128 ∧ width x = 8 ∧ x.rn.toNat ≠ 31 ∧
      pValue (pg x) 16 s.regs = m ∧ zValue (zt x) 128 s.regs = z ∧
      base x.rn s.regs = b ∧
      (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
      ∀ (real : Type) [SailReal real],
        DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
        CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  let x : Fields := ⟨0,0,0,0,0⟩
  let row : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have mem : row ∈ patterns := by simp [row,patterns]
  have act : row.active 0xe400e000#32 (-1) := ⟨of_decide_eq_true rfl,by decide +kernel⟩
  let q : Query := ⟨0xe400e000#32,-1,row,mem,act⟩
  have sel : (decoder Empty).select q = some st1bBiKey := pattern_first masks_separated mem act
  let s := {CntbRegistry.start with regs := Ld1bRegistry.regsAt m b (-1) (some (z.zeroExtend 2048)) CntbRegistry.start.regs}
  have h := CntbRegistry.ready
  have r : Ready st1bBi s := by
    refine ⟨rfl,rfl,h.aa64el0,by change (-1 : Int) < st1bBi.seeIndex; decide +kernel,(by intro k hk; cases hk),
      h.noAArch32Above,?_,?_,?_⟩
    · have impl := h.implementationParameters
      unfold ImplementationParametersWellFormed at impl ⊢
      exact impl
    · unfold SecurityEncodingValid
      exact h.securityEncoding
    · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
      exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩
  have enc : ThisInstrA64 s.regs := thisInstrA64_iff.2 rfl
  have mt := (vheWitnessMatches (-1)).full
  have phase : CycleExecReady s :=
    (Ld1bRegistry.inv_setup (u := s) m b (-1) (some (z.zeroExtend 2048)) rfl []).1.1.1

  have encoding : encode x = q.word := by change encode x = 0xe400e000#32; decide +kernel
  have vl : (lengthAt s.regs).toNat = 128 := by
    change (lengthAt CntbRegistry.start.regs).toNat = 128
    decide +kernel
  obtain ⟨ptr,pm,src⟩ : base x.rn s.regs = b ∧ pValue (pg x) 16 s.regs = m ∧ zValue (zt x) 128 s.regs = z :=
    st1bBi_sparse_reads m b z CntbRegistry.start.regs
  refine ⟨q,x,s,rfl,rfl,rfl,rfl,encoding,sel,r,phase,enc,mt,vl,by decide +kernel,by decide +kernel,
    pm,src,ptr,(sve_selected_word q st1bBi mem sel r).2,?_⟩
  intro real _
  suffices (⟨st1bBiKey,st1bBi⟩ : Pattern model).active q.word q.floor ∧
      (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
      DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s from this.2.2
  apply gb10_st1bBi_exact_query q x s sel encoding r phase enc mt
  intro _ active u seed hr hm _ live
  have regs : u.regs = Ld1bRegistry.regsAt m b 2148 (some (z.zeroExtend 2048)) CntbRegistry.start.regs := by
    rw [hr]
    exact reset_see _ (-1) 2148
  have mask : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (128 : Nat) 8)) s.regs = m := pm
  rw [vl,mask,show width x = 8 by decide +kernel] at active
  obtain ⟨out,term⟩ := go active u seed regs hm live
  rw [hr] at out term
  dsimp only
  rw [vl,src]
  rw [mask,ptr,show width x = 8 by decide +kernel,show lanes x 128 = 16 by decide +kernel,
    show x.imm4.toInt = 0 by decide +kernel,show (x.rn.toNat != 31) = true by decide +kernel]
  exact ⟨out,term⟩

end IsaWitness.Chip.GB10
