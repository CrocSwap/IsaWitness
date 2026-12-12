/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiNextFault
public import IsaWitness.Chip.GB10.St1bBiFifteen
public import IsaWitness.Chip.GB10.SvePartialUnique
public import IsaWitness.Chip.GB10.SveStrictPrefix
import IsaWitness.Std.Forms.Sve.St1bBi.Access
import all IsaWitness.Std.Forms.Sve.Bytes.Store
public import IsaWitness.Chip.GB10.SveFetchWB
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBiErrorPrefix
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve.St1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_st1bBi_last_call {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (count : (dataVATraceV3 (eventDelta s final)).length = 15) :
    let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * 16)
    ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (d : AccessDescriptor),
      ReachExec s sF sX drawn (encode x) ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) ∧
      some (start + 15#64).toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      Mem_set (start + 15#64) 1 d (lowByte (zValue (zt x) 128 s.regs) (width x) 15) u =
        .error (.User (.Error_ExceptionTaken ())) z := by
  intro start
  obtain ⟨size,bits,_⟩ := gb10_st1bBi_fifteen H matched host wb aligned view hit ok user count
  obtain ⟨done,i,rest,u,z,d,drawn,sF,sX,reach,dec,ev,cut,tr,missing,_,call⟩ :=
    gb10_st1bBi_next_fault H matched host wb aligned view hit ok user (by omega)
  rw [tr,List.length_map] at count
  rw [size,List.filter_eq_self.mpr (fun j hj => bits j (by simpa using hj))] at cut
  have index := congrArg (fun l : List Nat => l[15]?) cut
  change some 15 = (done ++ i :: rest)[15]? at index
  rw [List.getElem?_append_right (by omega),count] at index
  have last : 15 = i := Option.some.inj (show some 15 = some i from index)
  subst i
  have addr : address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) (Int.ofNat 15) = start + 15#64 := by
    rw [size]
    change Sail.BitVec.addInt (Bytes.base x.rn s.regs) ((x.imm4.toInt * 16 + 15) * 1) = _
    rw [Int.mul_one]
    simp only [start,Sail.BitVec.addInt,BitVec.ofInt_add,BitVec.add_assoc]
    rfl
  refine ⟨drawn,sF,sX,z,u,d,reach,dec,ev,?_⟩
  rw [← addr]
  exact ⟨missing,call⟩

end IsaWitness.Chip.GB10
end
