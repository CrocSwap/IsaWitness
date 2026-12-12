/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveSuccessEvents
public import IsaWitness.Chip.GB10.Ld1bBrDecoderEvents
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
theorem gb10_ld1bBr_events {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ EventsPrefix s final ∧
      ∃ (x : Fields), encode x = w ∧
      (x.rm == 31#5) = false ∧
      let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
      let mask := pValue (pg x) n s.regs
      let a := (Bytes.base x.rn s.regs,offset x.rm s.regs)
      dataVATraceV3 (eventDelta s final) = ((List.range' 0 n).filter fun j : Nat =>
        Mask.active mask 8 j).map (fun j : Nat => (some (address a j).toNat, 1, false)) := by
  let p : Pattern model := ⟨ld1bBrKey,ld1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨obs,drawn,sF,sX,reach,_,t,post,dec,pmu,done,_,gpr,pred,vec,mt,tags⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨fetch,g,pr,z⟩ := sve_stage_one_entry H reach aligned view
  have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
  have mtX := sve_fetch_match H reach matched
  have dq := dec
  rw [← eq] at dq
  have latch := inv.1.1.2.1.2
  obtain ⟨hostX,wbX⟩ := sve_fetch_wb H reach aligned view host wb
  obtain ⟨body,x,word,valid,trace⟩ := gb10_ld1bBr_decoder_events q sX sel ready phase latch mtX
    ram access inv hostX wbX t dq
  obtain ⟨last,topEq,pre,allEv⟩ := gb10_sve_success_events H reach q eq matched host aligned view dec body
  rw [ok] at topEq
  cases topEq
  refine ⟨obs,pre,x,word.trans eq,valid,?_⟩
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  unfold pValue Bytes.base offset at trace ⊢
  rw [SveFetchExample.length_frame H reach,pr,g,sp] at trace
  rw [allEv]
  exact trace

end IsaWitness.Chip.GB10
end
