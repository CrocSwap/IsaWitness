/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.SveSuccessEvents
public import IsaWitness.Chip.GB10.SveFetchWB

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

open Forms.Sve Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

open Leak


private theorem wide_byte_bound (size : BitVec 2)
    (wide : 8 < Sail.Int.toNatChecked (Int.shiftl 8 size.toNat)) :
    Sail.Int.toNatChecked (Int.ediv (128 : Nat) (Sail.Int.toNatChecked (Int.shiftl 8 size.toNat))) ≤ 8 := by
  have sizes : ∀ k : BitVec 2, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide +kernel
  rcases sizes size with h|h|h|h <;> subst size
  · exact False.elim ((by decide +kernel : ¬ 8 < Sail.Int.toNatChecked (Int.shiftl 8 (0#2).toNat)) wide)
  all_goals decide +kernel

open St1bBi in
theorem gb10_st1bBi_wide_events {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : WBMap s)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    (x : Fields) (word : encode x = w) (wide : 8 < width x) :
    (dataVATraceV3 (eventDelta s final)).length ≤ 8 := by
  have tr := (gb10_st1bBi_sp_events H matched aligned view hit host wb ok user x word).2
  rw [tr,List.length_map]
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_range',gb10_sve_length matched]
  exact wide_byte_bound x.size wide

open St1bBr in
theorem gb10_st1bBr_wide_events {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : WBMap s)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    (x : Fields) (word : encode x = w) (wide : 8 < width x) :
    (dataVATraceV3 (eventDelta s final)).length ≤ 8 := by
  obtain ⟨_,_,_,y,eq,_,tr⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
  have same : y = x := encode_inj (eq.trans word.symm)
  subst y
  rw [tr,List.length_map]
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_range',gb10_sve_length matched]
  exact wide_byte_bound x.size wide

end IsaWitness.Chip.GB10
end
