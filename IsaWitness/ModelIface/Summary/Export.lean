/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Summary.Interface.FrameFacts
import IsaWitness.ModelIface.Summary.Frame.Link.M0015
import IsaWitness.ModelIface.Summary.Frame.Link.M0040
import IsaWitness.ModelIface.Summary.Frame.Link.M0047
import IsaWitness.ModelIface.Summary.Frame.Link.M0059
import IsaWitness.ModelIface.Summary.Frame.Link.M0060
import IsaWitness.ModelIface.Summary.Frame.Link.M0062
import IsaWitness.ModelIface.Summary.Frame.Link.M0067
import IsaWitness.ModelIface.Summary.Frame.Link.M0073
import IsaWitness.ModelIface.Summary.Frame.Link.M0077
import IsaWitness.ModelIface.Summary.Frame.Link.M0097

public section

/-! [X] The frame facts, proved from the frame G facts `okL.F` (D664, D676). Each clause of
`FrameFacts` follows from one conjunct of `RespectsResult` and a literal fact about the
function's summary, checked by the kernel: the listed locations are outside `sig.F.wmask`,
`sig.F.wmask = 0`, or no memory-writing call kind is in `sig.F.calls`. Imported only by Release
(C8). -/

namespace IsaWitness.ModelIface.Summary

open IsaWitness.Std
set_option autoImplicit false

/-- Locations outside the written mask agree after any run. -/
theorem agree_of_respects {α : Type} {σ : FnSummary} {m : ArmFull.SailM α} (h : Respects σ m)
    (ls : List Loc) (hout : ∀ l ∈ ls, (1 <<< l.bit) &&& σ.wmask = 0) (s : St) :
    Agree ls s.regs (resultState (m s)).regs := by
  intro l hl
  exact (h s).1 l (hout l hl) l (List.Mem.head _)

/-- With an empty written mask, every location agrees after any run. -/
theorem agreeAll_of_respects {α : Type} {σ : FnSummary} {m : ArmFull.SailM α} (h : Respects σ m)
    (h0 : σ.wmask = 0) (s : St) (l : Loc) : Agree [l] s.regs (resultState (m s)).regs := by
  refine (h s).1 l ?_
  show (1 <<< l.bit) &&& σ.wmask = 0
  rw [h0]
  exact Nat.and_zero _

/-- Without a memory-writing call kind, memory and tags are unchanged after any run. -/
theorem mem_of_respects {α : Type} {σ : FnSummary} {m : ArmFull.SailM α} (h : Respects σ m)
    (hc : ∀ k ∈ memWriteKinds, k ∉ σ.calls) (s : St) :
    (resultState (m s)).mem = s.mem ∧ (resultState (m s)).tags = s.tags :=
  (h s).2.2.2.2.1 hc

instance frameFacts (L : FLaws) : FrameFacts L where
  frame_PMUEvent x :=
    agree_of_respects (okL.ArmFull.Functions.PMUEvent L x) _ (by decide +kernel)
  frame_SSAdvance x :=
    agree_of_respects (okL.ArmFull.Functions.SSAdvance L x) _ (by decide +kernel)
  frame_SPEPreExecution x :=
    agree_of_respects (okL.ArmFull.Functions.SPEPreExecution L x) _ (by decide +kernel)
  frame_NoFault__1 x :=
    agree_of_respects (okL.ArmFull.Functions.NoFault__1 L x) _ (by decide +kernel)
  frame_GranuleProtectionCheck x y :=
    agree_of_respects (okL.ArmFull.Functions.GranuleProtectionCheck L x y) _
      (by decide +kernel)
  frame_AArch64_TranslateAddress va acc al sz :=
    agree_of_respects (okL.ArmFull.Functions.AArch64_TranslateAddress L va acc al sz) _
      (by decide +kernel)
  regs_AArch64_GenerateDebugExceptions x :=
    agreeAll_of_respects (okL.ArmFull.Functions.AArch64_GenerateDebugExceptions L x)
      (by decide +kernel)
  regs_HaltingAllowed x :=
    agreeAll_of_respects (okL.ArmFull.Functions.HaltingAllowed L x) (by decide +kernel)
  regs_TranslationRegime x :=
    agreeAll_of_respects (okL.ArmFull.Functions.TranslationRegime L x) (by decide +kernel)
  regs_AArch64_GetTranslationStartInfo a b c d e :=
    agreeAll_of_respects (okL.ArmFull.Functions.AArch64_GetTranslationStartInfo L a b c d e)
      (by decide +kernel)
  regs_AArch64_RestrictPrediction a b :=
    agreeAll_of_respects (okL.ArmFull.Functions.AArch64_RestrictPrediction L a b)
      (by decide +kernel)
  regs_DebugTarget x :=
    agreeAll_of_respects (okL.ArmFull.Functions.DebugTarget L x) (by decide +kernel)
  frameMem_AArch64_CheckDebug a b c :=
    mem_of_respects (okL.ArmFull.Functions.AArch64_CheckDebug L a b c) (by decide +kernel)

end IsaWitness.ModelIface.Summary
