/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.PairReadScopeAF
public import IsaWitness.Release.TwoRun.LdpScope
import IsaWitness.Release.Export.InstructionFacts.TwoRun.PipePair
import IsaWitness.ModelIface.Step.Export.UserMappedLoad

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start config lookup loadAcc)
open IsaWitness.Release.TwoRun.LdpScope
set_option autoImplicit false
set_option maxRecDepth 20000

theorem scopeInput : ∃ (p : Nat → Prop) (va : BitVec 64) (s : State), LdpScope p va s :=
  ⟨_, _, _, scope⟩

theorem leafInput : ∃ (_ : Bool) (_ : State) (a : Nat), a % 8 = 0 :=
  ⟨false, { start with mem := start.mem.insert 0x3001 3 }, 0x3000, rfl⟩

/-- Clear AF in the last-level page descriptor. The mapped read now requests an update. -/
theorem updateInput : ∃ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64),
    acc.write = false ∧ ∃ alt, alt ∈ (translate c m acc va).alts ∧
      ∃ u, alt.update = some u := by
  let m : PhysMem := fun a => if a = 0x3001 then 3 else (lookup a).getD 0
  let acc := accessOf loadAcc true
  let hit := fun a : Alt => a.update.any fun u =>
    u.addr == 0x3000 && u.old == 0x20343 && u.new == 0x20743
  have h : (translate config m acc 0).alts.any hit = true := by
    unfold hit acc m
    decide +kernel
  obtain ⟨alt, ha, hu⟩ := List.any_eq_true.mp h
  refine ⟨config, m, acc, 0, rfl, alt, ha, ?_⟩
  cases he : alt.update with
  | none => simp [hit, he] at hu
  | some u => exact ⟨u, rfl⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
