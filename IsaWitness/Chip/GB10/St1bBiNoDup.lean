/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.SveByteNoDup
public import IsaWitness.Chip.GB10.SveUniqueByteRows
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.SveSuccessEvents
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.St1bBiDecodeAllEvents
public import IsaWitness.Chip.GB10.St1bBiPatternWalk
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Arch.Fetch.FetchStmt
public import IsaWitness.Chip.GB10.St1bBiDecodeTrace
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
public import IsaWitness.Chip.GB10.St1bBiStageOneIdle
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

open Leak

/-- Distinct active lanes write distinct virtual addresses, including
when adding the signed immediate crosses the 64-bit boundary. -/
theorem gb10_st1bBi_nodup {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : WBMap s)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    let rows := dataVATraceV3 (eventDelta s final)
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
    (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧
    ∀ row, rows.count row ≤ 1 := by
  obtain ⟨x,word⟩ := encode_onto w hit
  have tr := (gb10_st1bBi_sp_events H matched aligned view hit host wb ok user x word).2
  let vl := (SimdLength.lengthAt s.regs).toNat
  let n := lanes x vl
  let m := pValue (pg x) (St1bBiRegistry.predicateSize vl) s.regs
  have bound : n ≤ 256 := by
    unfold n lanes vl
    rw [gb10_sve_length matched]
    have valid := width_valid x
    simp at valid
    rcases valid with h | h | h | h <;> rw [h] <;> decide
  have unique := sve_byte_nodup (Bytes.base x.rn s.regs) (x.imm4.toInt * n) n
    (fun i => Mask.active m (width x) i) bound
  exact sve_unique_byte_rows (wr := true) (addr := fun i : Nat =>
    (address x.imm4.toInt n (Bytes.base x.rn s.regs) (Int.ofNat i)).toNat) tr unique

end IsaWitness.Chip.GB10
end
