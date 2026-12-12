/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiFaultEvents
import all IsaWitness.Std.Forms.Sve.Mask.Defs
import all IsaWitness.Std.Forms.Sve.Mask.Active
public import IsaWitness.Chip.GB10.SveByteNoDup
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength Forms.Sve Forms.Sve.Bytes Forms.Sve.Ld1bBi
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_ld1bBi_full_trace {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (full : (dataVATraceV3 (eventDelta s final)).length = 16) :
    final.regs.PSTATE.EL = EL0 ∧ EventsPrefix s final ∧
    ∃ x : Fields, encode x = w ∧
      (∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) 8 i = true) ∧
      dataVATraceV3 (eventDelta s final) = (List.range' 0 16).map (fun i : Nat =>
        (some (address x.imm4.toInt 16 (Bytes.base x.rn s.regs) i).toNat,1,false)) := by
  have user : final.regs.PSTATE.EL = EL0 := by
    apply Classical.byContradiction
    intro above
    have lt := (gb10_ld1bBi_fault_events H matched aligned view host wb hit ok above).2.1
    omega
  obtain ⟨_,pre,x,word,ptr,hptr,trace⟩ :=
    gb10_ld1bBi_events H matched aligned view host wb hit ok user
  rw [gb10_sve_length matched] at trace hptr
  let m := pValue (pg x) 16 s.regs
  let p := fun i : Nat => Mask.active m 8 i
  change dataVATraceV3 (eventDelta s final) = ((List.range' 0 16).filter p).map
    (fun i : Nat => (some (address x.imm4.toInt 16 ptr i).toNat,1,false)) at trace
  rw [trace,List.length_map] at full
  have all : (List.range' 0 16).filter p = List.range' 0 16 :=
    List.Sublist.eq_of_length (List.filter_sublist) (by rw [List.length_range']; exact full)
  have active (i : Nat) (hi : i < 16) : p i = true := by
    have mem : i ∈ List.range' 0 16 := by simpa using hi
    exact (List.mem_filter.mp (all.symm ▸ mem : i ∈ (List.range' 0 16).filter p)).2
  have any : Mask.anyActive m 8 = true := by
    have last : Mask.active m 8 15 = true := active 15 (by decide)
    have scan : Mask.scan (Mask.activeIndex m 8) (-1) 16 15 = some 15 := by
      rw [Mask.scan,Mask.activeIndex,if_pos last]
    simp only [Mask.anyActive,Sail.BitVec.length,show (fdiv_int (16 : Nat) (fdiv_int 8 8)).toNat = 16 by decide +kernel]
    have rev : (Mask.direction 16 true).start = 15 := rfl
    rw [rev,show (Mask.direction 16 true).step = -1 by rfl,scan]
    decide +kernel
  rw [all,hptr any] at trace
  exact ⟨user,pre,x,word,active,trace⟩

end IsaWitness.Chip.GB10
end
