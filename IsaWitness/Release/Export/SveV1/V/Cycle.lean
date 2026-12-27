/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.EventsPrefix
public import IsaWitness.Release.Export.SveV1.V.Trace
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3CallSub.Exc
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Walk
public import IsaWitness.Release.Export.SveV1.V.Register
public import IsaWitness.Release.Export.SveExit
public import IsaWitness.Release.Export.SveSelected
public import IsaWitness.Release.Export.UserSveInterrupt
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] stepSupplier
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Leak
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {real : Type} [SailReal real] {w : BitVec 32} {k : DeltaKey} {s f x : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem reachUpdate (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      x.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨m, rf, fetch, mid⟩ := reach
  obtain ⟨_, phase, _, _, _, _, _, alt, mem, pa, a, g, p, ok, updated, _⟩ :=
    fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
      IsaWitness.Export.S4.s4_fetchInstr H rf fetch
  obtain ⟨_, step, _, hm, _⟩ :=
    IsaWitness.ModelIface.Step.S3ExecChain.Facts.userMid_step f .__A64 w phase
  rw [mid] at step
  cases step
  refine ⟨pa, alt.update, ?_, hm.trans updated⟩
  have len := IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt _ _ _ _ H.noResidual
  have one : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts = [alt] := by
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp len
    rw [hy] at mem ⊢
    rw [List.mem_singleton.mp mem]
  rw [← IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H.hacc]
  unfold okResult
  rw [one]
  rcases alt with ⟨o, u⟩
  simp only at ok
  subst ok
  rfl

open ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Step.Cycle.L3A

end IsaWitness.Std.SveV1
