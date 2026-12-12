/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceFar
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveLateGpr
public import IsaWitness.Chip.GB10.SveTraceEndEsr
public import IsaWitness.Chip.GB10.SveLateEvents
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Chip.GB10.SveTraceEsr
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.SvePatternAbort
public import IsaWitness.Chip.GB10.SveAbortEndSyndrome
public import IsaWitness.Chip.GB10.SvePatternBranch
public import IsaWitness.Chip.GB10.SveReachedPc
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000
open IsaWitness.Std.Exception
open IsaWitness.Std.Leak (EventsPrefix dataVATraceV3 eventDelta)
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW

/-- An actual page-crossing data abort carries the execution trace through
to the complete cycle, including the address prefix and exception class. -/
private theorem sve_late_receipt {real : Type} [SailReal real]
    {w : BitVec 32} {s sF sX z final : IsaWitness.Std.State} {acc a : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s wCfg acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (pc : s.regs._PC = 0#64) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns) (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z)
    (trace : SveAbortTrace 4096#64 a (Register.SEE.set p.descriptor.seeIndex sX.regs) z)
    (ty : a.acctype = .AccessType_SVE) (pre : EventsPrefix sX z) (ep : CycleEpilogueReady z) (done : userEnd z = .ok () final) :
    EventsPrefix s final ∧ dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) ∧
    final.regs.gpr = s.regs.gpr ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = 0#64 ∧
    final.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf final.regs.PSTATE.EL) = 4096#64 ∧
    ((Release.Boundary.entryEsr final).toNat >>> 26) % 64 = 0x24 ∧
    ∃ (before : IsaWitness.Std.State) (rec : ExceptionRecord),
      rec.exceptype = .Exception_DataAbort ∧
      Iesb.Receipt Iesb.entrySub final.regs.PSTATE.EL rec 0#64 0 before z ∧
      (Release.Boundary.entryEsr final).getLsbD 6 = rec.syndrome.getLsbD 6 := by
  have scope : InScope s s.regs._PC acc wCfg := by cases H.tr <;> assumption
  have host := (Translate.Proof.cfgAt_facts scope.cfg).choose_spec.regime.trans
    ((Translate.Proof.cfgAt_facts cfg_eq).choose_spec.regime.symm.trans host_sve)
  obtain ⟨preAll,events⟩ := sve_late_events H reach host (by rw [pc]; rfl) view pre ep done
  have branch := gb10_sve_pattern_branch H matched reach p hp hit dec
  obtain ⟨saved,gpr⟩ := sve_late_end_gpr H reach trace ep branch done
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  let u : IsaWitness.Std.State := {sX with regs := Register.SEE.set p.descriptor.seeIndex sX.regs}
  have live : CycleExecReady u := cycleExecReady_see sX _ phase
  have latch : ThisInstrA64 u.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := sX.regs)).1 inv.1.1.2.1.2)
  obtain ⟨ec,before,rec,_,kind,receipt,bit⟩ := sve_trace_end_esr live latch trace ep branch done
  have far := sve_trace_end_far trace (by rw [ty]; rfl) live (by have mt := sve_fetch_match H reach matched; exact mt) ep done
  have origin : u.regs._PC = 0#64 := (sve_reached_pc H reach).1.trans pc
  rw [origin] at receipt
  exact ⟨preAll,events,gpr,saved.trans pc,far,ec,before,rec,kind,receipt,bit⟩

end IsaWitness.Chip.GB10
end
