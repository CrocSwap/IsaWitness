/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StoreReplayScope
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StorePairQRegs
import IsaWitness.Release.TwoRun.StorePairOp
import IsaWitness.ModelIface.Step.Export.TwoRunSeeReset
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.TwoRun.StorePlanExample
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Arch.Export.WritePCallPlan
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section

namespace Replay
open Single (source)
open IsaWitness.ModelIface.Step.TwoRun.SeeIndep
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier


private theorem bytes (m : Std.ExtHashMap Nat (BitVec 8)) (be : Bool) :
    let plan := (List.range 8).map (fun i => (0x20000 + i, (none : Option LeafUpdate)))
    let m' := plan.zipIdx.foldl (fun u (p,i) =>
      (applyUpdate be u p.2).insert p.1 ((0x800000000#64).extractLsb' (8 * i) 8)) m
    m'.get? 0x20000 = some 0 ∧ m'.get? 0x20004 = some 8 ∧
      m'.get? 0x2000c = m.get? 0x2000c := by
  let m' := (((((((m.insert 0x20000 0).insert 0x20001 0).insert 0x20002 0).insert
    0x20003 0).insert 0x20004 8).insert 0x20005 0).insert 0x20006 0).insert 0x20007 0
  change m'.get? 0x20000 = some 0 ∧ m'.get? 0x20004 = some 8 ∧
      m'.get? 0x2000c = m.get? 0x2000c
  simp only [m', Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  exact ⟨rfl,rfl,rfl⟩

theorem readback (s : State) (a : AccessDescriptor)
    (sc : InScope s 0 a config) (sa : Mem.Store.StoreAcc a)
    (gpr : a.acctype = .AccessType_GPR) (memOK : Mem.Store.MemPremises s)
    (hm : memOf s = byte)
    (hc : ∀ i : Fin 8, cfgAt s (0#64 + BitVec.ofNat 64 i.val) = some config)
    (le : runVal (BigEndian a.acctype) s = some false) :
    ∃ t, (Mem.Call.writeP 0 8 a true 0x800000000#64).run s = .ok () t ∧ t.regs = s.regs ∧
      t.mem.get? 0x20000 = some 0 ∧ t.mem.get? 0x20004 = some 8 ∧
      t.mem.get? 0x2000c = s.mem.get? 0x2000c := by
  have ha : accessOf a true = ⟨false,false,true,true⟩ := by
    unfold accessOf
    rw [gpr,sa.read,sa.write]
    rfl
  obtain ⟨ps,hp,ho⟩ := plan8 (acc := a) hm hc ha
  obtain ⟨t,ok,hr,hmem,_⟩ := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StorePairQRegs.storePairQ_regs s 0 a 8 false 0x800000000#64 config ps
    sc sa memOK (.inl rfl) rfl (by unfold Mem.Store.inQuantity16; decide +kernel)
    hp ho.1 ho.2.1 ho.2.2 le (by rw [gpr]; rfl)
  refine ⟨t,by simpa only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq] using ok,hr,?_⟩
  rw [hmem, Option.some.inj (hp.symm.trans (plan8Eq hm hc))]
  exact bytes s.mem config.ee

end Replay
end
end IsaWitness.Release.TwoRun.Store
