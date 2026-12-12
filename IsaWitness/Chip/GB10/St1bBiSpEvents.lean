/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- The full cycle contributes precisely the enabled one-byte writes,
in lane order. Addresses and predicate bits use the pre-fetch state. -/
theorem gb10_st1bBi_sp_events {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : WBMap s)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∀ x : Fields, encode x = w →
    EventsPrefix s final ∧
    let vl := (SimdLength.lengthAt s.regs).toNat
    let m := pValue (pg x) (St1bBiRegistry.predicateSize vl) s.regs
    let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
    dataVATraceV3 (eventDelta s final) =
      ((List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i).map
        (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, true)) := by
  intro x word
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨_,drawn,sF,sX,reach,_,t,_,hDec,_,_,_,_⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,_,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  have mt := sve_fetch_match H reach matched
  obtain ⟨_,gx,px,_⟩ := sve_stage_one_entry H reach aligned view
  obtain ⟨hostX,wbX⟩ := sve_fetch_wb H reach aligned view host wb
  obtain ⟨pre,tr⟩ := st1bBi_decode_all_events (real := real) x sX ready phase inv.1.1.2.1.2 mt
    ram access inv hostX wbX
    t (by rw [word]; exact hDec)
  obtain ⟨y,top,whole,trace⟩ := gb10_sve_success_events H reach q eq matched host aligned view hDec pre
  have same : final = y := (EStateM.Result.ok.inj (ok.symm.trans top)).2
  rw [same]
  refine ⟨whole,trace.trans ?_⟩
  have ptr : Bytes.base x.rn sX.regs = Bytes.base x.rn s.regs := by
    have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
      ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
    simp [Bytes.base,sp,gx]
  rw [SveFetchExample.length_frame H reach,ptr] at tr
  unfold pValue at tr
  rw [px] at tr
  exact tr

end IsaWitness.Chip.GB10
end
