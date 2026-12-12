/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrFaultTransfer
import IsaWitness.Chip.GB10.SveInactiveMask
import all IsaWitness.Chip.GB10.St1bBrSparseGate
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Std.Forms.Sve.St1bBr.Body

namespace IsaWitness.Chip.GB10.St1bBrRegistry.Sparse
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open Forms.Sve Forms.Sve.Bytes Forms.Sve.St1bBr RegistryV2 RegistryV2.Sve SimdLength
set_option autoImplicit false
set_option maxRecDepth 16000

/-- A nonempty indexed predicate whose first selected byte is unmapped.
The suffix can name any later lanes. -/
public theorem first_abort_release (m : BitVec 16) (b : BitVec 64) (i : Nat) (tail : List Nat)
    (lanes : ((List.range' 0 16).filter fun (j : Nat) => Mask.active m (8 : Nat) j) = i :: tail)
    (addr : address (b,b) i = 4096#64) :
    let s := start m b
    (decoder Empty).select query = some st1bBrKey ∧
    Ready st1bBr s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (lengthAt s.regs).toNat = 128 ∧ Mask.anyActive (pValue (pg fields) 16 s.regs) (width fields) = true ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e query.word s) ∧
    ∀ (real : Type) [SailReal real],
      DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  have active : Mask.anyActive m 8 = true := by
    cases e : Mask.anyActive m 8 with
    | true => rfl
    | false =>
      have mem : i ∈ ((List.range' 0 16).filter fun (j : Nat) => Mask.active m (8 : Nat) j) :=
        by rw [lanes]; simp
      obtain ⟨idx,on⟩ := List.mem_filter.mp mem
      have bound : i < 16 := by simpa using idx
      have off := sve_inactive_mask m 8 e i bound
      exact Bool.noConfusion (off.symm.trans on)
  exact selected_walk m b active fun u seed hr hm =>
    (first_abort m b i tail lanes addr u seed hr hm).1

/-- Lane two is first and lane five remains pending. -/
public theorem masked_first_abort_sat :
    let s := start 0x24 2047
    (decoder Empty).select query = some st1bBrKey ∧ CycleExecReady s ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e query.word s) ∧
    ∀ (real : Type) [SailReal real],
      DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  obtain ⟨sel,_,phase,_,_,_,_,word,done⟩ := first_abort_release 0x24 2047 2 [5] (by decide) (by decide)
  exact ⟨sel,phase,word,done⟩

end IsaWitness.Chip.GB10.St1bBrRegistry.Sparse
