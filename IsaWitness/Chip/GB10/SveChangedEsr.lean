/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- A changed-memory exceptional cycle reports EC24 even after userEnd.
Its direction bit is the one in the actual exception receipt. -/
theorem gb10_sve_changed_esr {real : Type} [SailReal real]
    {w : BitVec 32} {s sF sX z final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s sF sX drawn w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z)
    (done : userEnd z = .ok () final) (diff : z.mem ≠ sX.mem) :
    ((Release.Boundary.entryEsr final).toNat >>> 26) % 64 = 0x24 ∧
    ∃ (before : State) (rec : ExceptionRecord),
      rec.exceptype = .Exception_DataAbort ∧
      Iesb.Receipt Iesb.entrySub final.regs.PSTATE.EL rec s.regs._PC 0 before z ∧
      (Release.Boundary.entryEsr final).getLsbD 6 = rec.syndrome.getLsbD 6 := by
  obtain ⟨query,eq,_⟩ := sve_fetch_query w p hp hit
  have ep := sve_taken_ready H reach query eq matched dec
  obtain ⟨_,va,a,trace⟩ := gb10_sve_pattern_abort H matched reach p hp hit dec diff
  have branch := gb10_sve_pattern_branch H matched reach p hp hit dec
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  let u : State := {sX with regs := Register.SEE.set p.descriptor.seeIndex sX.regs}
  have live : CycleExecReady u := cycleExecReady_see sX _ phase
  have latch : ThisInstrA64 u.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := sX.regs)).1 inv.1.1.2.1.2)
  obtain ⟨ec,before,rec,_,kind,receipt,bit⟩ := sve_trace_esr live latch trace
  have pc : u.regs._PC = s.regs._PC := (sve_reached_pc H reach).1
  have el := (sve_taken_end ep branch done).2.1
  have bank : Release.Boundary.entryEsr final = Release.Boundary.entryEsr z := by
    unfold Release.Boundary.entryEsr
    rw [el,sve_taken_bank ep branch done]
  rw [bank,el,← pc]
  exact ⟨ec,before,rec,kind,receipt,bit⟩

end IsaWitness.Chip.GB10
end
