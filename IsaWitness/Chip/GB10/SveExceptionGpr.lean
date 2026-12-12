/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveUndefinedRegs
public import IsaWitness.Chip.GB10.SveStageOneExceptions
public import IsaWitness.Chip.GB10.SveTrapFlags
public import IsaWitness.Chip.GB10.SveFlagsFrame
public import IsaWitness.Chip.GB10.CntbAccessCycle
public import IsaWitness.Chip.GB10.WhileloAccessCycle
public import IsaWitness.Chip.GB10.Ld1bBiGateCycle
public import IsaWitness.Chip.GB10.St1bBiAbortCycle
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Chip.GB10.SveEndRegs
public import IsaWitness.Chip.GB10.SveUndefinedReturn
public import IsaWitness.Chip.GB10.SveAbortGpr
public import IsaWitness.Chip.GB10.SveEntryGprFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Arch.Fetch.FetchStmt
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

open IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdLength

/-- An observed exception at any of the fourteen sites preserves the entire GPR bank. -/
theorem gb10_sve_exception_gpr {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (obs : cycleA64Word s = some w) (above : final.regs.PSTATE.EL ≠ EL0) :
    final.regs.gpr = s.regs.gpr := by
  obtain ⟨drawn,sF,sX,z,reach,paths⟩ := gb10_sve_stage_one_exceptions H matched aligned view h ok obs above
  have initial := SveFetchExample.setup_field (fun r => r.gpr)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  rcases paths with ⟨bad,handler⟩ | ⟨dec,done,taken⟩
  · obtain ⟨_,_,before,rec,same,_,receipt⟩ := gb10_sve_undefined_return H matched reach h bad handler
    obtain ⟨_,regs⟩ := gb10_sve_undefined_regs H matched reach h bad
    rw [sve_entry_gpr receipt,same,regs]
    exact initial
  obtain ⟨q,eq,_⟩ := SveLibc.selected_at h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  have outcome := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [dec] at outcome
  have ep : CycleEpilogueReady z := by
    simpa only [CycleOutcomeReady,show IsExceptionTaken (.Error_ExceptionTaken ()) = true from rfl,ite_true] using outcome
  rw [(sve_end_regs ep done).1]
  have lift (see : Int) (r : Regs) (same : r = Register.SEE.set see sX.regs)
      (trap : SveGateReceipt r z ∨ ∃ va acc, SveAbortTrace va acc r z) :
      z.regs.gpr = s.regs.gpr := by
    rw [sve_trap_gpr trap,same]
    exact initial
  rcases taken with ⟨_,gate⟩ | ⟨_,gate⟩ | ⟨_,load⟩ | ⟨_,store⟩
  · exact lift cntb.seeIndex _ rfl (.inl gate)
  · exact lift whilelo.seeIndex _ rfl (.inl gate)
  · rcases load with gate | ⟨x,u,_,hr,_,_,_,trace⟩
    · exact lift ld1bBi.seeIndex _ rfl (.inl gate)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,abort⟩ := trace
    exact lift _ _ hr (.inr ⟨_,_,abort.2⟩)
  · rcases store with gate | ⟨x,u,_,_,_,hr,_,_,_,trace⟩
    · exact lift st1bBi.seeIndex _ rfl (.inl gate)
    obtain ⟨_,v,_,vr,_,_,_,_,_,_,_,_,_,_,_,_,abort⟩ := trace
    exact lift _ _ (vr.trans hr) (.inr ⟨_,_,abort⟩)

end IsaWitness.Chip.GB10
end
