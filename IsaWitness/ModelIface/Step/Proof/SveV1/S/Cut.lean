/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.B.Entry
public import IsaWitness.ModelIface.Step.Proof.SveV1.S.Plan

public section
namespace IsaWitness.Std.SveV1.Bytes
open Sail ArmFull ArmFull.Functions LdstKit Mem
set_option autoImplicit false

theorem choiceTrans {s t u : State} (a : t = { s with choiceOcc := t.choiceOcc })
    (b : u = { t with choiceOcc := u.choiceOcc }) :
    u = { s with choiceOcc := u.choiceOcc } := by
  refine b.trans ?_
  rw [a]

theorem bitsEntry [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
    {n : Nat} (site : Nat) (k : BitVec n → Prog) (s : State) :
    ∃ b, (Prog.choose site (.bits n) k).run s = (k b).run (bumpState site s) := by
  rw [pr.run_choose]
  obtain ⟨v,hv⟩ : ∃ v, Undef.run (.bits n) (nextLabel site s) (bumpState site s) =
      .ok v (bumpState site s) := ⟨_,rfl⟩
  exact ⟨v,by rw [hv]⟩

theorem storeDescEntry
    [pd : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
    (tag : Bool) (k : AccessDescriptor → Prog) (s : State) :
    ∃ u : State, u = { s with choiceOcc := u.choiceOcc } ∧
      (accSVEProgV2 .MemOp_STORE false true tag k).run s =
        (k (accSVEV2 .MemOp_STORE false true tag (adDraw s) s.regs)).run u :=
  ⟨_,skipOnly (accVectorSites s.regs) (bumpState 769 s),
    pd.accASIMDProg_run .MemOp_STORE false tag
      (fun d => k { d with acctype := .AccessType_SVE, contiguous := true }) s⟩

end IsaWitness.Std.SveV1.Bytes
