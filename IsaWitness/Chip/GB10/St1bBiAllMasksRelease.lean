/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiSparseRelease
public import IsaWitness.Chip.GB10.St1bAbortPost
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Mask.Active

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

/-- Any predicate and base on the writable-page fixture, including a first or later fault. -/
public theorem st1bBi_all_masks_release (m : BitVec 16) (b : BitVec 64) (z : BitVec 128) :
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
  apply st1bBi_sparse_release
  intro _ u seed hr hm live
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  have latch : ThisInstrA64 u.regs := by rw [hr]; exact thisInstrA64_iff.2 rfl
  have mt : MatchesChipFull gb10 u.regs := by rw [hr]; exact (vheWitnessMatches (-1)).full
  have ram := Ld1bRegistry.ram_setup m b 2148 (some (z.zeroExtend 2048)) hr hm
  have mem := Ld1bRegistry.mem_setup m b 2148 (some (z.zeroExtend 2048)) hr
  have inv := Ld1bRegistry.inv_setup m b 2148 (some (z.zeroExtend 2048)) hr []
  exact st1b_walk_post _ _ _ _ _ ha ram mem inv (sveByteWriteQ_accSVEV2 u false true true seed) latch mt

end IsaWitness.Chip.GB10
