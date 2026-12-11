/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.Cycle.Kit.Frame.Defs.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Frame.Defs.ExecFrame

/-!
# S3 (c): the execution frame

The exception-call receipts (`S3ExcCalls`) need, at the call's state, the synchronous-entry configuration and the
A64 encoding latch. `ExecFrame` collects them; a framed register update that misses `execFrameLocs` keeps it, and
every witness program writes only `s3DataLocs`, which misses `execFrameLocs`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem s3DataLocs_execFrame_disjoint : ∀ k ∈ execFrameLocs, ∀ l ∈ s3DataLocs, LocAlg.overlap k l = false := by
  decide +kernel

private theorem execFrame_congr {r r' : ArmFull.Regs} (hf : r'.FeatureImpl = r.FeatureImpl)
    (he : r'.«__ThisInstrEnc» = r.«__ThisInstrEnc»)
    (hv : r'.bank_Int .__max_implemented_sveveclen = r.bank_Int .__max_implemented_sveveclen)
    (hm : r'.bank_Int .__max_implemented_smeveclen = r.bank_Int .__max_implemented_smeveclen)
    (h : ExecFrame r) : ExecFrame r' := by
  have hfa : ∀ f, featureAt r' f = featureAt r f := fun f => by simp only [featureAt, hf]
  have hv' : Register.__max_implemented_sveveclen.get r' = Register.__max_implemented_sveveclen.get r := hv
  have hm' : Register.__max_implemented_smeveclen.get r' = Register.__max_implemented_smeveclen.get r := hm
  unfold ExecFrame CycleSynchronousEntryConfig Exception.EntryLivenessConfig Regime.noAArch32Above at h ⊢
  obtain ⟨⟨⟨h1, h2, ⟨h3a, h3b, h3c⟩, h4, h5, h6, h7, h8, h9⟩, t, n⟩, ha⟩ := h
  refine ⟨⟨⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
    simp only [hfa, thisInstrA64_iff, he, ImplementationParametersWellFormed, maximumNonStreamingVectorLength, hv', hm']
      at * <;> assumption

private theorem agree_get {l : Loc} {a b : ArmFull.Regs} (h : LocAlg.AgreeAt l a b) : l.copy a b = b := h

/-- **H-set for the frame.** A framed register update disjoint from `execFrameLocs` keeps `ExecFrame`. -/
theorem execFrame_frames_disjoint (fp : Footprint) (g : ArmFull.Regs → ArmFull.Regs) (fr : fp.Frames g)
    (hd : ∀ k ∈ execFrameLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false) (r : ArmFull.Regs) (h : ExecFrame r) :
    ExecFrame (g r) := by
  have ag : ∀ l ∈ execFrameLocs, LocAlg.AgreeAt l (g r) r := fun l hl => LocAlg.frames_unchanged fr (hd l hl) r
  have e1 := agree_get (ag (.field .FeatureImpl) (by simp [execFrameLocs]))
  have e2 := agree_get (ag (.field .«__ThisInstrEnc») (by simp [execFrameLocs]))
  have e3 := agree_get (ag (.bInt .__max_implemented_sveveclen) (by simp [execFrameLocs]))
  have e4 := agree_get (ag (.bInt .__max_implemented_smeveclen) (by simp [execFrameLocs]))
  refine execFrame_congr ?_ ?_ ?_ ?_ h
  · simpa [Loc.copy] using (congrArg (fun r : ArmFull.Regs => r.FeatureImpl) e1)
  · simpa [Loc.copy] using (congrArg (fun r : ArmFull.Regs => r.«__ThisInstrEnc») e2)
  · simpa [Loc.copy, RegMap.set] using (congrArg (fun r : ArmFull.Regs => r.bank_Int .__max_implemented_sveveclen) e3)
  · simpa [Loc.copy, RegMap.set] using (congrArg (fun r : ArmFull.Regs => r.bank_Int .__max_implemented_smeveclen) e4)

/-- Every witness-program register update keeps the frame. -/
theorem execFrame_s3Data (fp : Footprint) (g : ArmFull.Regs → ArmFull.Regs) (fr : fp.Frames g)
    (hfp : ∀ l ∈ fp, l ∈ s3DataLocs) (r : ArmFull.Regs) (h : ExecFrame r) : ExecFrame (g r) :=
  execFrame_frames_disjoint fp g fr (fun k hk l hl => s3DataLocs_execFrame_disjoint k hk l (hfp l hl)) r h

end


end IsaWitness.Std.Cycle.Proof
