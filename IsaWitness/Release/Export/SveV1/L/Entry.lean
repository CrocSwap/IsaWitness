/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.SveV1.L
public import IsaWitness.Chip.Interface.SveV1.LV2
public import IsaWitness.Cycle.Export.SveV1.M
public import IsaWitness.Release.Export.SveV1.V.Controls
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Cycle Cycle.Proof UserView Exception
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Permit only the architectural entry effect between two full-bank frames. -/
theorem loadTakenZ {s t before z : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} {e : exception}
    (ctx : Iesb.EntryCtx el before) (quiet : CatchQuiet before)
    (cfg : CycleSynchronousEntryConfig before.regs) (level : before.regs.PSTATE.EL = EL0)
    (vl : SimdLength.lengthAt before.regs = 128)
    (pre : before.regs._Z = s.regs._Z)
    (take : AArch64_TakeException el rec ret off before = .error (.User e) z)
    (post : t.regs._Z = z.regs._Z) : LoadFacts.entryZ s t := by
  obtain ⟨aa, _, no32, _, _, _, _, _, ready⟩ := cfg.1
  unfold LoadFacts.entryZ
  rw [← pre, post]
  exact takeUpperL el rec ret off before z ctx quiet e level no32 aa ready vl take

/-- The successful fetch and userEnd each preserve all Z bits. -/
theorem loadExecTakenZ {s f x before z t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int} {e : exception}
    {see : Int} (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w)
    (same : before.regs = Register.SEE.set see x.regs)
    (ctx : Iesb.EntryCtx el before) (quiet : CatchQuiet before)
    (cfg : CycleSynchronousEntryConfig before.regs)
    (take : AArch64_TakeException el rec ret off before = .error (.User e) z)
    (idle : Register.SPESampleInFlight.get z.regs = false)
    (done : userEnd z = .ok () t) : LoadFacts.entryZ s t := by
  haveI := stepSupplier
  obtain ⟨ps, _, _, _, bank, _, _, length, _⟩ := fetchView H reach
  obtain ⟨_, _, _, _, post, _⟩ := endControls idle done
  refine loadTakenZ ctx quiet cfg ?_ ?_ ?_ take post
  · rw [same]
    exact congrArg ProcState.EL ps |>.trans H.ready.el0
  · rw [same]
    exact length.trans (matchedLength matched)
  · rw [same]
    exact bank

end IsaWitness.Std.SveV1
