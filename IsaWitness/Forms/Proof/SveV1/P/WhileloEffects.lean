/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.WhileloData
import IsaWitness.Forms.Proof.SveV1.P.VLRules
import IsaWitness.Forms.Kit.Calls.Table
import IsaWitness.Forms.Kit.Writes.Table
import IsaWitness.Forms.Kit.Raises.Table
import IsaWitness.Forms.Kit.Choices.Table
import IsaWitness.Forms.Kit.Draws.Table

open IsaWitness.Std
namespace IsaWitness.Forms.Impl.Forms.Sve.Whilelo

theorem storeWrites {n : Nat} (i : Fin 16) (v : BitVec n) :
    (storeP i v).Writes writeSet := by
  refine .choose fun _ => .setRegs ?_ .done
  intro l h
  simp only [List.mem_singleton] at h
  subst l
  simp [writeSet, predicates]

end IsaWitness.Forms.Impl.Forms.Sve.Whilelo
wk_rule IsaWitness.Forms.Impl.Forms.Sve.storeP IsaWitness.Forms.Impl.Forms.Sve.Whilelo.storeWrites

public section
namespace IsaWitness.Forms.Impl.Forms.Sve.Whilelo
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem calls : program.Every (·.Calls program.calls) := by ck_walk
theorem writes : program.Every (·.Writes program.writes) := by wk_walk
theorem kinds : program.Every (·.Raises program.raiseKinds) := by rk_walk
theorem choices : program.Every (·.ChoiceSites program.choices) := by ch_walk
theorem draws : program.Every (·.DrawsSafe) := by ds_walk

end IsaWitness.Forms.Impl.Forms.Sve.Whilelo
