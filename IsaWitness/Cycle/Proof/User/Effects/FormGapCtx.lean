/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.RegisterProjection
public import IsaWitness.Cycle.Proof.S3V2.Class
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreCompose

/-! # User L2 (M9) Preserve the original decode projection across a SEE retry. -/

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal

namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false
public section

variable {canon inv : InventoryWitnesses} {s sF sX r : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
  {w : BitVec 32} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
  {real : Type} [SailReal real]

theorem formGapCtx_direct (H : S3HypFullG canon inv s c acc)
    (reach : ReachExec s sF sX drawn w) (_form : ExecForm real inv w sX r d cs)
    (direct : classify inv w = some d ∧ r = sX) :
    GapCtx canon (censusWritesFp d.witness) r := by
  obtain ⟨-, rfl⟩ := direct
  exact gapCtx_of_run canon H reach (censusWritesNC d.witness) d.witness.effects.calls
    (fun _ hl => censusWritesNC_gap hl)

theorem formGapCtx [SailReal.Laws real] [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreAlg.Facts] [RestoreCompose.Facts]
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF sX drawn w)
    (form : ExecForm real inv w sX r d cs) :
    GapCtx canon (censusWritesFp d.witness) sX ∧ ExecInvP (censusWritesFp d.witness) sX r := by
  refine ⟨gapCtx_of_run canon H reach (censusWritesNC d.witness) d.witness.effects.calls
    (fun _ hl => censusWritesNC_gap hl), ?_⟩
  have hi := (hF.reachExec_execInv H reach).1
  rcases form.2.2 with ⟨_, rfl⟩ | ⟨d0, c0, e, cl, hc, ctx, he, hs, _⟩
  · exact execInvP_start ⟨hi, RestoreAlg.Facts.restore_self _ _⟩
  have hw : ExecInvW [.bInt .SEE] sX r :=
    hF.seeRetryInv_of_link H.invCanon (hF.drawsSafe_s3_free _ _ _ _ H) cl hc ctx he hs hi
  let W := censusWritesFp d.witness
  have hd : W.Pairwise Exception.Disj :=
    (hF.census_enc_v2 inv s c acc H _ _ d.inInv).1.2.2.2.1
  have hR : Footprint.restore [.bInt .SEE] sX.regs r.regs = sX.regs := hw.2
  refine ⟨⟨hw.1, ?_⟩, ?_⟩
  · have hm : Loc.bInt .SEE ∈ W := List.mem_insert_self
    rw [RestoreCompose.Facts.restore_perm (List.perm_cons_erase hm) hd]
    change Footprint.restore ([Loc.bInt .SEE] ++ W.erase (.bInt .SEE)) sX.regs r.regs = _
    rw [RestoreCompose.Facts.restore_append, hR, RestoreAlg.Facts.restore_self]
  · intro k hk
    have dis := see_disjoint_projection k (List.mem_append_right _ hk)
    have h1 : k.copy r.regs sX.regs = sX.regs := by
      calc
        _ = k.copy r.regs (Footprint.restore [.bInt .SEE] sX.regs r.regs) := by rw [hR]
        _ = Footprint.restore [.bInt .SEE] sX.regs (k.copy r.regs r.regs) :=
          UserView.LocAlg.copy_restore_comm dis _ _ _
        _ = sX.regs := by rw [UserView.LocAlg.copy_self, hR]
    exact UserView.LocAlg.agreeAt_symm h1

end
end IsaWitness.Cycle.Proof.User.Effects
