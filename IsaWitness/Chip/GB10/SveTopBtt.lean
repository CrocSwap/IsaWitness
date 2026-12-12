/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.SveFetchRelease
public import IsaWitness.Chip.GB10.SveReachTop
public import IsaWitness.Chip.GB10.SveSuffixBtt
import all IsaWitness.Chip.GB10.SveReachBody
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Frame.Internal.BttCycle
import all IsaWitness.Std.UserView.CycleBttAssemblyDefs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Btt IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000

/-- The top handler preserves the non-reset branch state on both execution paths. -/
public theorem gb10_sve_top_btt {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (mem : Mem.Store.MemPremises s) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__TopLevel (real := real) ()) s := by
  have k := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.2.2
  have body : KeepsBtt (sve_decoded_body (real := real) drawn w) sX := sve_suffix_btt drawn k
  have hp := (sve_fetch_frame H reach mem).1
  intro _
  rw [sve_reach_top_eq reach H.ready.cfg.debugOff]
  exact keeps_tryCatchI (h := topHandler) body (fun ex t => toKeeps (topHandlerK ex) t) ((cycleExecReady_iff sX).1 hp).1.btt

end IsaWitness.Chip.GB10
