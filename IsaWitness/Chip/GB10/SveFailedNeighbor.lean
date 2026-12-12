/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLastCall
public import IsaWitness.Chip.GB10.SveFifteenFault
public import IsaWitness.Chip.GB10.SvePageOrder
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_failed_neighbor {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    (dataVATraceV3 (eventDelta s final)).length = 15 →
    ∃ (last : BitVec 64) (wr : Bool) (pre : List (Option Nat × Nat × Bool)),
      dataVATraceV3 (eventDelta s final) = pre ++ [(some last.toNat,1,wr)] ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read (last + 1#64) 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set (last + 1#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above count
  obtain ⟨b,dir,head,call⟩ := gb10_sve_last_call H matched host wb aligned view p hp hit ok above count
  obtain ⟨start,wr,tr⟩ := gb10_sve_fifteen_fault H matched host wb aligned view p hp hit ok above count
  rw [tr] at head
  change some (some (start + 0#64).toNat,1,wr) = some (some b.toNat,1,dir) at head
  rw [BitVec.add_zero] at head
  have same := BitVec.eq_of_toNat_eq (Option.some.inj (Prod.mk.inj (Option.some.inj head)).1)
  subst b
  have split : List.range' 0 15 = List.range' 0 14 ++ [14] := by decide
  rw [split,List.map_append,List.map_cons,List.map_nil] at tr
  refine ⟨start + 14#64,wr,_,tr,?_⟩
  rw [BitVec.add_assoc]
  exact call

end IsaWitness.Chip.GB10
end
