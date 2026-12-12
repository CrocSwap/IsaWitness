/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrEventWalk
public import IsaWitness.Chip.GB10.SveWalkControls
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveSuccessEvents
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.St1bBrPatternWalk
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

open Leak Leak.Sve
/-- The data trace is the ordered list of active lane addresses, with
one byte written per lane, including any repeated addresses. -/
theorem gb10_st1bBr_events {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : ∀ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) →
      WBMap {s with mem := applyUpdate c.ee s.mem u})
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    EventsPrefix s final ∧ ∃ x : Fields, encode x = w ∧ (x.rm == 31#5) = false ∧
      let vl := (SimdLength.lengthAt s.regs).toNat
      let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
      dataVATraceV3 (eventDelta s final) =
        ((List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i).map
          (fun i : Nat => (some (addr (Int.ofNat i)).toNat,1,true)) := by
  let p : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨obs,drawn,sF,sX,reach,_,t,_,hDec,_,_,_,gpr,pred,vec,memory,_⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
  have mt := sve_fetch_match H reach matched
  obtain ⟨⟨pa,u,hTr,hMem⟩,gx,px,zx⟩ := sve_stage_one_entry H reach aligned view
  obtain ⟨x,word,rm,regs,y,d,yr,ym,ye,valid,walk⟩ := gb10_st1bBr_event_walk (real := real)
    q sX sel ready phase inv.1.1.2.1.2 mt ram access inv t (by rw [eq]; exact hDec)
  have live := Decode.cycleExecReady_sameRegs (t := y) yr (cycleExecReady_see sX st1bBr.seeIndex phase)
  obtain ⟨back,mp,iv⟩ := sve_walk_frame ram access inv yr ym live
  obtain ⟨hy,wy⟩ := sve_walk_controls H reach yr host (by rw [ym,hMem]; exact wb _ _ hTr)
  have ha : y.regs.PSTATE.nRW = 0#1 := by rw [yr]; exact ready.aarch64
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  have ptr : Bytes.base x.rn sX.regs = Bytes.base x.rn s.regs := by
    simp [Bytes.base,sp,gx]
  have off : offset x.rm sX.regs = offset x.rm s.regs := by simp [offset,gx]
  rw [SveFetchExample.length_frame H reach,ptr,off] at walk
  unfold pValue zValue at walk
  rw [zx,px] at walk
  let vl := (SimdLength.lengthAt s.regs).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let src := zValue (zt x) vl s.regs
  let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
  obtain ⟨pre,tr⟩ := store_success_trace m src (width x) (lanes x vl) addr
    S3StraddleSat.witFp ha back mp hy wy iv valid ((store_completed ..).mpr walk)
  obtain ⟨f,top,hPrefix,events⟩ := gb10_sve_success_events H reach q eq matched host aligned view hDec
    ((EventsPrefix.of_eq ye).trans pre)
  cases top.symm.trans ok
  unfold eventDelta at tr
  rw [ye] at tr
  exact ⟨obs,gb10_sve_pattern_next H matched aligned view p hp hit ok user,
    hPrefix,x,word.trans eq,rm,events.trans tr⟩

end IsaWitness.Chip.GB10
end
