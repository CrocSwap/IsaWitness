/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Defs.ErrorCalls
public import IsaWitness.Release.Export.Defs.TakenRegs
public import IsaWitness.Cycle.Export.UserFormGap
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.WriteV2Base

/-! # User L2 (M9) Lift primitive error projections through the census program. -/

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Effects
namespace IsaWitness.Release.Export.Proof.Effects
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hRCM : RestoreComposeMono.Facts] [leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves]

theorem set_census {W : Footprint} {r : State} (hd : W.Pairwise Exception.Disj)
    (g : State → Regs → Regs) (fp : Footprint) (set : CensusSet W g fp)
    (dis : ∀ k ∈ Exception.Iesb.entryReadLocs ++ errorOrderUserLocs, ∀ l ∈ fp,
      LocAlg.overlap k l = false)
    (fr : ∀ s, fp.Frames (g s)) (s : State) (hi : ExecInvP W r s) :
    ExecInvP W r {s with regs := g s s.regs} := by
  have entry := fun k hk => dis k (List.mem_append_left _ hk)
  have hw : ExecW r {s with regs := g s s.regs} :=
    leaves.prog_runOK_execInvTS_sets (E := fun _ => True) (cs := []) (rks := [])
      (Q := fun _ _ => True) (Term := fun _ => False) r W hd
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (.setRegs g fp .done) (.inl ⟨entry, trivial⟩)
      (ProgSetsSatI.setRegs set .done) (.setRegs .done) (.setRegs .done)
      trivial (.setRegs fr .done) trivial s hi.1
  refine ⟨⟨⟨hw, fun k hk => LocAlg.agreeAt_trans (hi.1.1.2 k hk)
    (LocAlg.agreeAt_symm (LocAlg.frames_unchanged (fr s) (entry k hk) s.regs))⟩,
    hRCM.restore_trans hd _ _ _ hi.1.2 (hRCM.restore_frame_mono set.1 (fr s s.regs))⟩, ?_⟩
  exact fun k hk => LocAlg.agreeAt_trans (hi.2 k hk)
    (LocAlg.agreeAt_symm (LocAlg.frames_unchanged (fr s)
      (dis k (List.mem_append_right _ hk)) s.regs))

end IsaWitness.Release.Export.Proof.Effects
