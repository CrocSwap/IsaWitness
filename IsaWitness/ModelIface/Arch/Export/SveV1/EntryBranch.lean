/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Tail

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
namespace IsaWitness.ModelIface.Arch.SveV1
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

private def SetsBranch {α : Type} (m : SailM α) : Prop :=
  ∀ s v z, m s = .ok v z → z.regs.__BranchTaken = true

private theorem bindBranch {α β : Type} {m : SailM α} {k : α → SailM β}
    (h : ∀ v, SetsBranch (k v)) : SetsBranch (m >>= k) := by
  intro s v z ok
  simp only [bind, EStateM.bind] at ok
  split at ok
  · exact h _ _ _ _ ok
  · cases ok

private theorem vectorBranch (vo : Int) : SetsBranch (Exception.vecTail vo) := by
  have last : SetsBranch (writeReg Register.__BranchTaken true) := by
    intro s v z ok
    cases ok
    rfl
  unfold Exception.vecTail
  refine bindBranch fun _ => ?_
  unfold BranchTo
  refine bindBranch fun _ => ?_
  dsimp only
  split <;> exact bindBranch fun _ => last

variable [IsaWitness.ModelIface.ModelFacts.ForArch]

theorem entryBranch {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64}
    {off : Int} {s z : State} (ctx : Iesb.EntryCtx el s) (quiet : CatchQuiet s)
    (run : AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.__BranchTaken = true := by
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    Iesb.takeException_segment el rec ret off s z ctx quiet _ run
  have path : EntrySeg2 el rec ret off s _ w := ⟨s2, u, hr, hm, hs⟩
  obtain ⟨_, _, vo, _, psr, _, rec', _, u5, u6, _, _, _, _, _, _, _, tail, regs, _, _⟩ :=
    takeException_cuts_of_segment el rec ret off s ctx quiet _ w path
  have last : SetsBranch (Exception.post5 el rec' ret off false false vo psr) := by
    rw [Exception.post5_split, Exception.p5R_split]
    repeat' (first | exact vectorBranch _ | apply bindBranch; intro _)
  have frame : z.regs = w.regs := congrArg Prod.fst same
  rw [frame, regs]
  exact last u5 () u6 tail

end IsaWitness.ModelIface.Arch.SveV1
