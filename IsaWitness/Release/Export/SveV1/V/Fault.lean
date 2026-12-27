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
public import IsaWitness.Chip.Interface.SveV1.V.Fault
public import IsaWitness.Base.Interface.SveV1.R
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Whilelo
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.Release.Export.SveV1.Site
public import IsaWitness.Release.Export.SveV1.V.Register
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.Release.Export.SveV1.Step

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] stepSupplier
variable {real : Type} [SailReal real] {s f x z : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem registerGate (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (reg : RegisterKey k)
    (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    SveGateReceipt (Register.SEE.set k.desc.see x.regs) z ∧ z.regs.__BranchTaken = true := by
  obtain ⟨mt, enc⟩ := reachedMatch H matched reach
  have phase := (reachedPhase H reach).1
  have path := registerPath (real := real) reg hit ((reachedReady H reach).1 k) phase enc mt
  rw [bad] at path
  have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready k.desc.see phase
  exact ⟨gateBodyReceipt seen mt path, gateBodyBranch seen mt path⟩

end IsaWitness.Std.SveV1
