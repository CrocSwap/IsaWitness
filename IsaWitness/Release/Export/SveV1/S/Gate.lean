/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.Reached
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Release.Export.SveSp
public import IsaWitness.Release.Export.SveV1.S.FinishControl
public import IsaWitness.Release.Export.SveV1.V.Base
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1.V.Trap
public import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
public import IsaWitness.Release.Export.SveV1.L.Gate
public import IsaWitness.Release.Export.SveV1.L.Entry
public import IsaWitness.Release.Export.SveRegisterCuts
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception Leak IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem ByteStopL.noSuccess {x t : State}
    (stop : ByteStopL x (.ok () t)) : False := by
  rcases stop with ⟨_, _, bad⟩ | ⟨a, el, rec, _, ctx, quiet, take⟩
  · cases bad
  exact (
    _root_.IsaWitness.Std.Exception.Iesb.takeException_observed el rec a.regs._PC 0 a ctx quiet).1
      () t take.symm

theorem storeBiSuccess {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ready : Ready .st1bBi s) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () t) :
    let r := Register.SEE.set DeltaKey.st1bBi.desc.see s.regs
    t.regs = r ∧ ∃ u, u.regs = r ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (storeFinish w true (SimdLength.lengthAt s.regs).toNat).run u = .ok () t := by
  have path := selectedStoreBi (real := real) chip ram memory inv ready hit
  dsimp only at path
  rw [ok] at path
  rcases path with stop | ⟨u, same, run⟩
  · exact stop.noSuccess.elim
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready _ inv.1.1.1)
  obtain ⟨back, mem, state⟩ := sveWalkFrame ram memory inv same.1 same.2.1 live
  rcases storeFinishControl w true (by intro h; cases h) back state mem with
    ⟨z, normal, _, regs⟩ | ⟨_, _, _, err, _⟩ | ⟨v, fr, sp⟩
  · have eq := (EStateM.Result.ok.inj (run.trans normal)).2
    subst z
    refine ⟨regs.trans same.1, u, same.1, same.2.1, same.2.2.2, ?_⟩
    rw [same.1] at run
    exact run.symm
  · cases run.trans err
  · have phase := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (show v.regs = u.regs from congrArg (·.regs) fr) live
    have chipV : MatchesChipFull gb10 v.regs := by
      rw [show v.regs = u.regs from congrArg (·.regs) fr, same.1]; exact chip
    obtain ⟨_, fault, _⟩ := spFaultEvents v phase chipV
    cases run.trans (sp.trans fault)

end IsaWitness.Std.SveV1
