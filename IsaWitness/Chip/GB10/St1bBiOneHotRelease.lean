/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiAllMasksRelease
import all IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Forms.Sve.Mask.Defs
import all IsaWitness.Std.Forms.Sve.St1bBi.Body

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


/-- Put the single active byte at the writable page end or the first unmapped byte. -/
public theorem st1bBi_one_hot_release (i : Fin 16) (fault : Bool) (z : BitVec 128) :
    let m := 1#16 <<< i.val
    let va := if fault then 4096#64 else 4094#64
    let b := va - BitVec.ofNat 64 i.val
    ((List.range' 0 16).filter fun (j : Nat) => Forms.Sve.Mask.active m 8 j) = [i.val] ∧
    Forms.Sve.Mask.anyActive m 8 = true ∧ address 0 16 b i.val = va ∧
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
  have all : ∀ (j : Fin 16) (bad : Bool),
      let bits := 1#16 <<< j.val
      let target := if bad then 4096#64 else 4094#64
      ((List.range' 0 16).filter fun (l : Nat) => Forms.Sve.Mask.active bits 8 l) = [j.val] ∧
      Forms.Sve.Mask.anyActive bits 8 = true ∧
      address 0 16 (target - BitVec.ofNat 64 j.val) j.val = target := by decide +kernel
  intro m va b
  obtain ⟨one,active,ptr⟩ := all i fault
  exact ⟨one,active,ptr,st1bBi_all_masks_release m b z⟩

end IsaWitness.Chip.GB10
