/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedLoadScope
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
/-- Execute the full eight-byte GB10 load, with the selected mapping and frame. -/
theorem mapped_load_run [IsaWitness.ModelIface.ModelFacts.ForArch]
    [h : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts] :
    ∃ (acc : AccessDescriptor) (v : BitVec 64) (t : State),
      DataLoadAcc acc ∧ InScope start 0#64 acc config ∧
      (Mem.Call.read 0#64 8 acc).run start = .ok v t ∧
      t.regs = start.regs ∧ t.mem = start.mem ∧
      ∀ i < 8, start.mem.get? (0x20000 + i) = some (v.extractLsb' (8 * i) 8) := by
  have data : DataLoadAcc loadAcc := ⟨.inl rfl,rfl,rfl,rfl,rfl,rfl⟩
  have chunks : ∀ alt ∈ (translate config (memOf start) (accessOf loadAcc true) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧
        pa + 8 ≤ 2 ^ 56 ∧ ∀ i < 8, ((applyUpdate config.ee start.mem alt.update).get?
          (pa + i)).isSome := by
    intro alt ha
    obtain ⟨⟨a,g,p,ok⟩, hu⟩ := load_leaf ha
    refine ⟨_, _, _, _, ok, by decide +kernel, by decide, ?_⟩
    intro i hi
    rw [hu, applyUpdate, start_get]
    have backed : ∀ j : Fin 8, (lookup (0x20000 + j.val)).isSome := by decide +kernel
    exact backed ⟨i,hi⟩
  obtain ⟨v,t,run,alt,ha,pa,a,g,p,ok,hr,hm,vals,_⟩ :=
    h.memRead2_quantitySingle_run (n := 8) false loadScope data memory (by decide)
      (by unfold inQuantity16; decide) rfl little (fun _ => rfl) chunks
  obtain ⟨⟨_,_,_,ho⟩,hu⟩ := load_leaf ha
  rw [ho] at ok
  cases ok
  rw [hu] at hm vals
  refine ⟨loadAcc,v,t,data,loadScope,?_,hr,hm,vals⟩
  change Mem_read 0#64 8 loadAcc start = _
  unfold Mem_read
  simp only [show (8 == 1 || 8 == 2 || 8 == 4 || 8 == 8 || 8 == 16) = true from rfl,
    ArmFull.assert, Sail.ConcurrencyInterfaceV1.PreSail.assert, ite_true, pure_bind,
    Functor.map, EStateM.map, run,
    Sail.BitVec.castWidth_eq]

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
