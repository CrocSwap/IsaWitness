/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SveActualEvents
public import IsaWitness.Release.Export.L6SveErrorMemory
public import IsaWitness.Release.Export.L6SveGateClass
public import IsaWitness.Release.Export.SveV1.V.Exception
public import IsaWitness.Release.Export.SveV1.V.Cycle
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.L6IrqEvents
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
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
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] stepSupplier
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Leak
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

theorem siteGateMemory {real : Type} [SailReal real] {base : Nat} {s t : State}
    {w : BitVec 32} {k : DeltaKey} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (site : (s.regs._PC.toNat - base, w, k) ∈ Libc.sites)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z, ReachExec s f x drawn w ∧
      (∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
        x.mem = applyUpdate c.ee s.mem u) ∧ t.mem = z.mem ∧
      ((∀ see, SveGateReceipt (Register.SEE.set see x.regs) z → t.mem = x.mem) ∧
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
         .error (.User (.Error_Undefined ())) z → t.mem = x.mem)) ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧ execHandler drawn.1 drawn.2
          (.Error_Undefined ()) z = .error (.User (.Error_ExceptionTaken ())) t) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () t ∧
        SiteFault k w x z)) := by
  obtain ⟨_, _, _, drawn, f, x, z, reach, _, paths⟩ := siteException H matched site ok obs above
  have hit := maskOfSelection (Libc.selectedAt site)
  have last : t.mem = z.mem := by
    rcases paths with ⟨bad, handler⟩ | ⟨bad, done, _⟩
    · obtain ⟨_, _, _, same, _, _, _, receipt, _⟩ :=
        selectedUndefinedRoute H reach hit matched bad handler
      obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := receipt
      exact mem.trans same
    · exact (endMemory (takenIdle H matched reach hit bad) done).1
  refine ⟨drawn, f, x, z, reach, reachUpdate H reach, last, ⟨?_, ?_⟩, paths⟩
  · intro see gate
    have err : ∃ ex, (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User ex) z := by
      rcases paths with ⟨bad, _⟩ | ⟨bad, _⟩ <;> exact ⟨_, bad⟩
    obtain ⟨ex, bad⟩ := err
    rcases siteErrorMemory H matched reach site bad with same | ⟨_, _, _, abort⟩
    · exact last.trans same
    · exact (gateNotAbort (reachedPhase H reach).1 (reachedMatch H matched reach).2
        gate abort).elim
  · intro bad
    rcases siteErrorMemory H matched reach site bad with same | ⟨he, _⟩
    · exact last.trans same
    · cases he

end IsaWitness.Std.SveV1
