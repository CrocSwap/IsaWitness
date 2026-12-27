/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitLoadU
public import IsaWitness.Cycle.Export.InstructionData.Proof.InstrFrame.Locs
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.Phases
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Forms.Export
public import IsaWitness.Forms.Export.InstructionData.Common.Data2
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Export.SvebCardVal
public import IsaWitness.ModelIface.Arch.Export.SvebReadPlan
public import IsaWitness.ModelIface.Arch.Export.UserReadFrame
public import IsaWitness.ModelIface.Arch.Export.UserReadRegs
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Proof.Entry.ResetRun
public import IsaWitness.Release.Export.ReadReadyView
public import IsaWitness.Release.Export.SvebLdp
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.Release.Export.SvebRegForm
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.KitLoadUGpr`: unsigned-offset single loads at the GPR file (D1999; kit L3.2)

`KitLoadU.loadU_instr` at card level, as `SvebCardKit.ldp_gpr` for `ldp`: with the cycle at EL0 and
the read a PLANNED read (`ReadReady`, non-pair), one unsigned-offset single load
(`loadUProg dsz regsz sg Rn Rt off`, `Rn ≠ SP`, `Rt ≠ XZR`) advances the PC by 4, leaves memory as
the planned read does (`PlannedReadPost`: bytes from the plan, at `X[Rn] + off`, `dbytes dsz`
bytes), and sets `X[Rt]` to the value `val` that `hreach` binds to `loadVal` of the read bytes.
The value lemmas (`loadVal` per width and signedness) are separate.
-/

@[expose] public noncomputable section
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.Export.KitLoad
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

/-- `plannedRead_run` for the single (non-pair) read call `Mem.Call.read`. -/
theorem plannedReadU_run
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (h : IsaWitness.Std.Leak.ReadReady s va acc n false) :
    ∃ v t, (Call.mem (Mem.Call.read va n acc)).run s = .ok v t ∧
      PlannedReadPost s va n v t := by
  obtain ⟨c, plan, hI, hA, hM, hsz, hps, hsc, hpe, hpo, hbk, hlt, hord, -, hlow⟩ := h
  obtain ⟨v, t, hrun, hrd, -, -, -, hby, hmem, -⟩ :=
    IsaWitness.Std.Mem.Store.SvebM1b.readCallPlan s va acc n false c plan hI hA hM hsz hps hsc
      hpe hpo hbk hlt hord
  exact ⟨v, t, hrd rfl, readCallPlan_regs hI hA hM hsz hps hsc hpe hpo hbk hlt hord hrun,
    c, plan, hpe, hby, hmem, fun hdis =>
      (readFrameOfPlan hI hA hM hsz hps hsc hpe hpo hbk hlt hord hlow hdis (Or.inl hrun)).2⟩

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

end IsaWitness.Release.Export.KitLoad
end
