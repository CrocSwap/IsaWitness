/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiObservedLane
import all IsaWitness.Chip.GB10.SveByteNoDup
public import IsaWitness.Chip.GB10.St1bBiSpEvents
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.St1bBiErrorPrefix
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength IsaWitness.Std.Exception.SvcDecode
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes
theorem gb10_st1bBi_unique_lane {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {va : Nat} (seen : some va ∈ (dataVATraceV3 (eventDelta s final)).map Prod.fst) :
    cycleA64Word s = some w ∧
    ∃ x : Fields, encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
      ∃ i : Nat, i < lanes x vl ∧ Mask.active mask (width x) i = true ∧
        (addr i).toNat = va ∧
        ∀ j : Nat, j < lanes x vl → (addr j).toNat = va → j = i := by
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp seen
  obtain ⟨obs,x,word,i,hi,active,atRow⟩ :=
    gb10_st1bBi_observed_lane H matched aligned view host wb hit ok mem
  rw [atRow] at eq
  let n := lanes x (lengthAt s.regs).toNat
  let b := Bytes.base x.rn s.regs
  let off := x.imm4.toInt * n
  have addrI : (Sail.BitVec.addInt b ((off + i) * 1)).toNat = va := Option.some.inj eq
  have bound : n ≤ 256 := by
    unfold n lanes
    rw [gb10_sve_length matched]
    have hw := width_valid x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with h | h | h | h <;> rw [h] <;> decide
  refine ⟨obs,x,word,i,hi,active,addrI,?_⟩
  intro j hj addrJ
  change i < n at hi
  change j < n at hj
  rcases Nat.lt_trichotomy j i with lt | same | gt
  · exact False.elim (distinct b off j i lt (by omega) (addrJ.trans addrI.symm))
  · exact same
  · exact False.elim (distinct b off i j gt (by omega) (addrI.trans addrJ.symm))
end IsaWitness.Chip.GB10
end
