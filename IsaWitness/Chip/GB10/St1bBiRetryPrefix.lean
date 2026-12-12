/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiNextFault
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.St1bBiShortMask
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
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

private theorem retry_rows {α : Type} {short retry tail : List α} {a : α}
    (replay : retry = (short ++ a :: tail).take retry.length) :
    (short.length ≤ retry.length → short <+: retry) ∧
    (short.length < retry.length → ∃ extra, retry = short ++ a :: extra) := by
  constructor
  · intro le
    apply List.prefix_iff_eq_take.mpr
    change short = retry.take short.length
    conv => rhs; rw [replay,List.take_take,Nat.min_eq_left le,List.take_left]
  · intro lt
    have e : retry.length - short.length = (retry.length - short.length - 1) + 1 := by omega
    refine ⟨tail.take (retry.length - short.length - 1),?_⟩
    rw [List.take_append,List.take_of_length_le (Nat.le_of_lt lt),e,List.take_succ_cons] at replay
    exact replay

theorem gb10_st1bBi_retry_prefix {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBi.mask = st1bBi.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (size : lanes x 128 = lanes y 128)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * lanes x 128) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128))
    (mask : ∀ i : Nat, i < lanes x 128 →
        Mask.active (pValue (pg x) 16 s.regs) (width x) i =
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs)
    ∃ (i : Nat) (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (d : AccessDescriptor)
        (tail : List (Option Nat × Nat × Bool)),
      ReachExec s sF sX drawn (encode x) ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      some (addr i).toNat ∉ rows.map Prod.fst ∧
      Mem_set (addr i) 1 d (lowByte (zValue (zt x) 128 s.regs) (width x) i) u =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      retry = (rows ++ (some (addr i).toNat,1,true) :: tail).take retry.length ∧
      (rows.length ≤ retry.length → rows <+: retry) ∧
      (rows.length < retry.length → ∃ extra, retry = rows ++ (some (addr i).toNat,1,true) :: extra) := by
  intro retry rows addr
  have same : ((List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i) =
      ((List.range' 0 (lanes y 128)).filter fun i : Nat =>
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) := by
    rw [← size]
    apply List.filter_congr
    intro i hi
    apply mask
    obtain ⟨k,bound,rfl⟩ := List.mem_range'.mp hi
    simpa using bound
  obtain ⟨again,pre,replayed⟩ :=
    gb10_st1bBi_completed_prefix H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂
  obtain ⟨done,j,rest,u,z,d,drawn,sF,sX,reach,dec,_,cut,tr,missing,_,call⟩ :=
    gb10_st1bBi_next_fault H matched host wb aligned view hit ok user pos
  let f := fun i : Nat => (some (address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) i).toNat,1,true)
  have shifted (i : Nat) : f i =
      (some (address y.imm4.toInt (lanes y 128) (Bytes.base y.rn s₂.regs) i).toNat,1,true) := by
    have shift (base : BitVec 64) (off : Int) :
        Sail.BitVec.addInt base ((off + i) * 1) =
          Sail.BitVec.addInt (Sail.BitVec.addInt base off) i := by
      rw [Int.mul_one]
      simp only [Sail.BitVec.addInt,BitVec.ofInt_add,BitVec.add_assoc]
    change (some (Sail.BitVec.addInt (Bytes.base x.rn s.regs)
        ((x.imm4.toInt * lanes x 128 + i) * 1)).toNat,1,true) =
      (some (Sail.BitVec.addInt (Bytes.base y.rn s₂.regs)
        ((y.imm4.toInt * lanes y 128 + i) * 1)).toNat,1,true)
    rw [shift,shift (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128),start]
  have functions := funext shifted
  have shared : retry <+: ((List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i).map f := by
    unfold retry
    rw [replayed,same,functions]
    exact pre.map _
  have replay := List.prefix_iff_eq_take.mp shared
  rw [cut,List.map_append,List.map_cons] at replay
  have exactTrace : retry = (rows ++ (some (addr j).toNat,1,true) :: rest.map f).take retry.length := by
    unfold rows
    rw [tr]
    exact replay
  exact ⟨j,drawn,sF,sX,z,u,d,rest.map f,reach,dec,missing,call,exactTrace,retry_rows exactTrace⟩

end IsaWitness.Chip.GB10
end
