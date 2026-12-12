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
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapDefs
import all IsaWitness.Std.Kit.Translate.Internal.View
public import IsaWitness.Chip.GB10.SveFetchExec
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
public import IsaWitness.Chip.GB10.St1bBrEvents
import all IsaWitness.Std.Model.UserView.LocAlg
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
open IsaWitness.Std.Kit.Core.ObservationFrame
theorem sve_fetch_update_wb {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (wb : WBMap s) :
    ∀ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) →
      WBMap {s with mem := applyUpdate c.ee s.mem u} := by
  intro pa uo tr
  have hIn : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  let sM : State := {s with mem := applyUpdate c.ee s.mem uo}
  have hm : sM.mem = applyUpdate c.ee s.mem uo := rfl
  have hTI : TakenInv s sM := by
    cases uo with
    | none => exact takenInv_congr hm rfl (takenInv_refl s)
    | some u =>
      unfold Translate.okResult at tr
      split at tr
      · rename_i pa' attrs ng gp upd eq
        cases tr
        exact takenInv_update (takenInv_refl s) hIn.cfg rfl
          (alt := ⟨.ok pa attrs ng gp, some u⟩) (acc := fetchAccess)
          (by rw [eq]; exact List.mem_singleton_self _) rfl rfl hm
      · cases tr
  intro va c' hcfg ac hf hd alt' ha pa' a' ng gp ho
  have ce : cfgAt sM va = cfgAt s va :=
    ArchFacts.cfgAtControlLocal _ _ va (fun l _ => LocAlg.copy_self l s.regs)
  have hs := ce.symm.trans hcfg
  obtain ⟨alt₀, hAlt, he⟩ := (takenInv_translate hTI hs ac).2 alt' ha pa' a' ng gp ho
  exact wb va c' hs ac hf hd alt₀ hAlt pa' a' ng gp he

/-- The data trace is the ordered list of active lane addresses, with
one byte written per lane, including any repeated addresses. -/
theorem gb10_st1bBr_initial_events {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : WBMap s)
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
  exact gb10_st1bBr_events H matched host (sve_fetch_update_wb H wb) aligned view hit ok user

end IsaWitness.Chip.GB10
end
