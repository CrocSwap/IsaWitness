/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveAccess
public import IsaWitness.Release.Export.SveBaseLog
public import IsaWitness.Release.Export.SveByteNormal
public import IsaWitness.Release.Export.SveGateFrame
public import IsaWitness.Release.Export.SveSp
public import IsaWitness.Release.Export.SveV1.B
public import IsaWitness.Release.Export.SveV1.L.FoldControl
public import IsaWitness.Release.Export.SveV1.P.Decode
public import IsaWitness.Release.Export.SveV1.S.FinishControl
public import IsaWitness.Release.Export.SveV1.V.Base
public import IsaWitness.Release.Export.SveV1.V.Byte
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1.V.Trace
public import IsaWitness.Release.Export.SveV1.V.Trap
public import IsaWitness.Release.Export.SveV1.Libc
public import IsaWitness.Base.Interface.SveV1.R
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Whilelo
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.Release.Export.SveV1.Site
public import IsaWitness.Release.Export.SveV1.V.Fault
public import IsaWitness.Release.Export.SveV1.V.EndFlags
public import IsaWitness.Release.Export.SveCycleFacts
public import IsaWitness.Release.Export.UserSveInterrupt
public import IsaWitness.Release.Export.SvePreempt
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.SveRegisterCycleLog
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
import IsaWitness.Release.Export.UserSveMatched

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView Leak
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

theorem selectedException (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z, ReachExec s f x drawn w ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧ execHandler drawn.1 drawn.2
          (.Error_Undefined ()) z = .error (.User (.Error_ExceptionTaken ())) t) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () t)) := by
  obtain ⟨drawn, f, x, reach⟩ := observedReach H obs
  obtain ⟨post, _⟩ := selectedAtReach (real := real) H matched reach hit
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  obtain ⟨y, _, result, iff⟩ := releaseSuffix drawn phase cfg post
  have top := topOfOutcome reach H.ready.cfg.debugOff result
  rw [ok] at top
  cases top
  rcases result with ⟨a, _, run, _⟩ | ⟨ex, z, err, rest⟩
  · exact (above (iff.mpr ⟨a, run⟩)).elim
  refine ⟨drawn, f, x, z, reach, ?_⟩
  rcases rest with ⟨taken, done⟩ | ⟨rfl, handler⟩
  · have eq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | cases taken
    subst ex
    exact .inr ⟨err, done⟩
  · exact .inl ⟨err, handler⟩

end IsaWitness.Std.SveV1
