/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveSuccessEvents
public import IsaWitness.Chip.GB10.Ld1bBrMaskBound
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.Ld1bBrNextFault
public import IsaWitness.Chip.GB10.Ld1bBrErrorPrefix
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.Ld1bBrPatternWalk
public import IsaWitness.Chip.GB10.Ld1bBrStageOneFrame
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveWordRetires
public import IsaWitness.Chip.GB10.SveRetiredMemory
public import IsaWitness.Chip.GB10.SveRetiredRegs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.Ld1bBr SimdLength Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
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

theorem gb10_ld1bBr_retry_prefix {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (x : Fields) (word : encode x = w)
    {w₂ : BitVec 32}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (hit₂ : w₂ &&& ld1bBr.mask = ld1bBr.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (above : final₂.regs.PSTATE.EL ≠ EL0) (y : Fields) (word₂ : encode y = w₂)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (offset y.rm s₂.regs).toNat)
    (masks : ∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) 8 i =
      Mask.active (pValue (pg y) 16 s₂.regs) 8 i)
    (positive : 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let short := dataVATraceV3 (eventDelta s₂ final₂)
    let retry := dataVATraceV3 (eventDelta s final)
    ∃ (va : BitVec 64) (tail : List (Option Nat × Nat × Bool))
      (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
      retry = (short ++ (some va.toNat,1,false) :: tail).take retry.length ∧
      (short.length ≤ retry.length → short <+: retry) ∧
      (short.length < retry.length → ∃ extra, retry = short ++ (some va.toNat,1,false) :: extra) ∧
      some va.toNat ∉ short.map Prod.fst ∧
      ReachExec s₂ sF sX drawn w₂ ∧
      (__DecodeExecute (real := real) .__A64 w₂ : SailM Unit) sX = .error (.User ex) z ∧
      short = dataVATraceV3 (eventDelta sX z) ∧
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z := by
  let p := fun i : Nat => Mask.active (pValue (pg x) 16 s.regs) 8 i
  let q := fun i : Nat => Mask.active (pValue (pg y) 16 s₂.regs) 8 i
  have same : (List.range' 0 16).filter p = (List.range' 0 16).filter q := by
    apply List.filter_congr
    intro i hi
    exact masks i (by simpa using hi)
  have addr (i : Nat) : address (Bytes.base x.rn s.regs,offset x.rm s.regs) i =
      address (Bytes.base y.rn s₂.regs,offset y.rm s₂.regs) i := by
    change Sail.BitVec.addInt (Bytes.base x.rn s.regs) (((offset x.rm s.regs).toNat + (i : Int)) * 1) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (((offset y.rm s₂.regs).toNat + (i : Int)) * 1)
    simp only [Sail.BitVec.addInt] at start
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc,start]
  have tr := (gb10_ld1bBr_mask_bound H matched aligned view host wb hit ok x word).2
  rw [gb10_sve_length matched] at tr
  let retry := dataVATraceV3 (eventDelta s final)
  let short := dataVATraceV3 (eventDelta s₂ final₂)
  change retry = (((List.range' 0 16).filter p).take retry.length).map
    (fun i : Nat => (some (address (Bytes.base x.rn s.regs,offset x.rm s.regs) i).toNat,1,false)) at tr
  simp only [same,addr] at tr
  obtain ⟨i,done,rest,drawn,sF,sX,z,u,ex,d,cut,_,_,_,events,unseen,reach,dec,obs,call⟩ :=
    gb10_ld1bBr_next_fault H₂ matched₂ aligned₂ view₂ host₂ wb₂ hit₂ ok₂ above positive y word₂
  let f := fun j : Nat => (some (address (Bytes.base y.rn s₂.regs,offset y.rm s₂.regs) j).toNat,1,false)
  change (List.range' 0 16).filter q = done ++ i :: rest at cut
  rw [cut,List.map_take,List.map_append,List.map_cons] at tr
  let fault := address (Bytes.base y.rn s₂.regs,offset y.rm s₂.regs) i
  have replay : retry = (short ++ (some fault.toNat,1,false) :: rest.map f).take retry.length := by
    unfold short
    rw [events]
    exact tr
  have pair := retry_rows replay
  exact ⟨fault,rest.map f,drawn,sF,sX,z,u,ex,d,replay,pair.1,pair.2,unseen,reach,dec,obs,call⟩

end IsaWitness.Chip.GB10
end
