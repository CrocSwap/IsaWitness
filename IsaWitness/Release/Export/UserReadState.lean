/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadControls
public import IsaWitness.Cycle.Export.UserReadState
public import IsaWitness.ModelIface.Step.Export.UserReadControls

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation

theorem readSame [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]
    {W : Footprint} {sX s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (ht : t.tags = s.tags) (h : ExecInvW W sX s) : ExecInvW W sX t :=
  dc.execInvW_same_regs hr (takenInv_congr' hm ht h.1.1.2.2.2.2.2) h

/-- The read-address version of descriptor separation from the v10 call-state proof.
The legacy field uses write-address separation and is kept separate. -/
theorem readDisjointAtCall [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {W : Footprint} {sX s : State} (h : ReadDescDisjoint sX)
    (inv : ExecInvW W sX s) : ReadDescDisjoint s :=
  (read_map_call inv).1 h

theorem ReadOpenV2.toReadOpen
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [db : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
    [ed : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Step.S3DcKit.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (o : ReadOpenV2) : ReadOpen where
  walkV3 := o.walkV3
  walkV2 := o.walkV2
  singleV3 := o.singleV3
  singleV2 := o.singleV2
  readExec := o.readExec
  controls := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadControls.readControls
  memory := memPremises_of_execInvW'
  same := readSame
  align := o.align
  endian := o.endian
  flat := o.flat
  disjoint := o.disjoint

end IsaWitness.Std.Leak.TypedMem
