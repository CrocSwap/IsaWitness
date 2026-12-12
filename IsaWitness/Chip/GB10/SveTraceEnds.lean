/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.SveByteNoDup
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SvePrefixOrder
public import IsaWitness.Chip.GB10.Ld1bBiPrefixOrder
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.Ld1bBrEqualFault
public import IsaWitness.Chip.GB10.SveStrictPrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBr.Access
import all IsaWitness.Std.Forms.Sve.St1bBi.Access
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve
open scoped List

theorem sve_trace_ends {start : BitVec 64} {wr : Bool} {done : List Nat}
    {n : Nat} {enabled : Nat → Bool} (bound : n ≤ 16)
    (pre : done <+: (List.range' 0 n).filter enabled)
    {rows : List (Option Nat × Nat × Bool)}
    (trace : rows = done.map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)))
    {lo hi : Nat} (first : some lo ∈ rows.map Prod.fst) (last : some hi ∈ rows.map Prod.fst)
    (gap : (lo + 15) % (2^64) = hi % (2^64)) :
    n = 16 ∧ start.toNat = lo ∧ enabled 0 = true ∧ enabled 15 = true ∧
      done = (List.range' 0 16).filter enabled := by
  rw [trace,List.map_map] at first last
  obtain ⟨i,mi,ei⟩ := List.mem_map.mp first
  obtain ⟨j,mj,ej⟩ := List.mem_map.mp last
  have val (k : Nat) (hk : k ∈ done) : k < n ∧ enabled k = true := by
    simpa using List.mem_filter.mp (pre.mem hk)
  obtain ⟨bi,ai⟩ := val i mi
  obtain ⟨bj,aj⟩ := val j mj
  have small (k : Nat) (hk : k < n) : (BitVec.ofInt 64 k).toNat = k := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show k < 2^64 by omega))]
    rfl
  have l : (start + BitVec.ofInt 64 i).toNat = lo := Option.some.inj ei
  have h : (start + BitVec.ofInt 64 j).toNat = hi := Option.some.inj ej
  rw [BitVec.toNat_add,small i bi] at l
  rw [BitVec.toNat_add,small j bj] at h
  change (lo + 15) % (2^64) = hi % (2^64) at gap
  have bs := start.isLt
  have e : i = 0 ∧ j = 15 ∧ n = 16 ∧ start.toNat = lo := by omega
  obtain ⟨rfl,rfl,rfl,eq⟩ := e
  refine ⟨rfl,eq,ai,aj,?_⟩
  obtain ⟨tail,cut⟩ := pre
  cases tail with
  | nil => simpa using cut
  | cons k tail =>
    have ord := sve_byte_order 16 enabled
    rw [← cut] at ord
    have gt := (List.pairwise_append.mp ord).2.2 _ mj k (List.mem_cons_self ..)
    have mem : k ∈ (List.range' 0 16).filter enabled := by rw [← cut]; simp
    have lt : k < 16 := by simpa using (List.mem_filter.mp mem).1
    omega

theorem gb10_sve_trace_ends {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {lo hi : Nat} (first : some lo ∈ (dataVATraceV3 (eventDelta s final)).map Prod.fst)
    (last : some hi ∈ (dataVATraceV3 (eventDelta s final)).map Prod.fst)
    (gap : (lo + 15) % (2^64) = hi % (2^64)) :
    ∃ (pg : Fin 16) (width : Nat) (wr : Bool),
      let m := Bytes.pValue pg 16 s.regs
      Mask.active m width 0 = true ∧ Mask.active m width 15 = true ∧
      dataVATraceV3 (eventDelta s final) =
        ((List.range' 0 16).filter fun i : Nat => Mask.active m width i).map
          (fun i : Nat => (some (BitVec.ofNat 64 lo + BitVec.ofInt 64 i).toNat,1,wr)) := by
  have empty : dataVATraceV3 (eventDelta s final) ≠ [] := by
    intro nil
    simp [nil] at first
  have span (base : BitVec 64) (off : Int) (wr : Bool) (pg : Fin 16) (width : Nat)
      {n : Nat} {done : List Nat} (bound : n ≤ 16)
      (pre : done <+: (List.range' 0 n).filter fun i : Nat => Mask.active (Bytes.pValue pg 16 s.regs) width i)
      (tr : dataVATraceV3 (eventDelta s final) = done.map (fun i : Nat =>
        (some (Sail.BitVec.addInt base ((off + i) * 1)).toNat,1,wr))) :
      ∃ (pg : Fin 16) (width : Nat) (wr : Bool),
        let m := Bytes.pValue pg 16 s.regs
        Mask.active m width 0 = true ∧ Mask.active m width 15 = true ∧
        dataVATraceV3 (eventDelta s final) =
          ((List.range' 0 16).filter fun i : Nat => Mask.active m width i).map
            (fun i : Nat => (some (BitVec.ofNat 64 lo + BitVec.ofInt 64 i).toNat,1,wr)) := by
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc] at tr
    obtain ⟨_,l,onL,onH,full⟩ := sve_trace_ends bound pre tr first last gap
    refine ⟨pg,width,wr,onL,onH,?_⟩
    rw [← l,BitVec.ofNat_toNat,← full]
    exact tr
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,rfl⟩ := Ld1bBr.encode_onto w hit
    obtain ⟨done,pre,tr⟩ := gb10_ld1bBr_completed_prefix H matched host wb aligned view hit ok
    exact span (Bytes.base x.rn s.regs) (Ld1bBr.offset x.rm s.regs).toNat false (Ld1bBr.pg x) 8 (Nat.le_refl 16) pre tr
  · obtain ⟨x,rfl⟩ := Ld1bBi.encode_onto w hit
    obtain ⟨done,pre,tr⟩ := gb10_ld1bBi_completed_prefix H matched host wb aligned view hit ok
    exact span (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) false (Ld1bBi.pg x) 8 (Nat.le_refl 16) pre tr
  · obtain ⟨x,rfl⟩ := St1bBr.encode_onto w hit
    obtain ⟨done,pre,tr⟩ := gb10_st1bBr_completed_prefix H matched host wb aligned view hit ok
    have lim := sve_gb10_lanes matched (St1bBr.width_valid x)
    rw [gb10_sve_length matched] at lim
    exact span (Bytes.base x.rn s.regs) (St1bBr.offset x.rm s.regs).toNat true (St1bBr.pg x) (St1bBr.width x) lim pre tr
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    obtain ⟨done,pre,tr⟩ := gb10_st1bBi_completed_prefix H matched host wb aligned view hit ok
    have lim := sve_gb10_lanes matched (St1bBi.width_valid x)
    rw [gb10_sve_length matched] at lim
    exact span (Bytes.base x.rn s.regs) (x.imm4.toInt * (St1bBi.lanes x 128)) true (St1bBi.pg x) (St1bBi.width x) lim pre tr

end IsaWitness.Chip.GB10
end
