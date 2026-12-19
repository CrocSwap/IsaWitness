/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.ReadMap
public import IsaWitness.Cycle.Proof.User.Translation.FlatDescRead
public import IsaWitness.Cycle.Proof.User.Translation.ExecUpdate
public import IsaWitness.Cycle.Proof.S3V2.PartMid
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg

@[expose] public noncomputable section
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hFW : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [hRA : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

theorem reachExec_readMap [hf : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {canon inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (hReach : ReachExec s sF sX drawn w)
    : (ReadDescDisjoint s → ReadDescDisjoint sX) ∧
      ∀ P, ReadPAInjOn s P → ReadPAInjOn sX P := by
  obtain ⟨ti, same, _⟩ := reachExec_update hCL hS4 H hReach
  exact read_map_taken ti same

end IsaWitness.Cycle.Proof.User.Translation
