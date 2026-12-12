/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.DataMemory

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
public section
variable {u : State}

theorem ram_setup (m b see z) (hr : u.regs = regsAt m b see z CntbRegistry.start.regs)
    (hm : u.mem = CntbRegistry.start.mem) : DataMemoryBacked u := by
  have hb := CntbRegistry.ram
  have cfg := cfg_setup m b see z hr
  have phys : Translate.memOf u = Translate.memOf CntbRegistry.start := by unfold Translate.memOf; rw [hm]
  refine ⟨fun va => (cfg va).symm ▸ hb.cfg va, ?_, ?_, ?_, ?_⟩
  · intro va c hc
    have h := hb.walkBacked va c ((cfg va).symm.trans hc)
    simpa only [phys,BackedRam,hm] using h
  · intro va c hc
    have h := hb.pageBacked va c ((cfg va).symm.trans hc)
    simpa only [phys,BackedRam,hm] using h
  · intro va c hc a hf hw alt ha pa attrs ng gp ho va2 c2 hc2
    rw [phys] at ha ⊢
    exact hb.tablesProtected va c ((cfg va).symm.trans hc) a hf hw alt ha pa attrs ng gp ho
      va2 c2 ((cfg va2).symm.trans hc2)
  · intro k
    have i := inv_setup m b see z hr []
    have r := i.1.1.1.1.user
    have h := bigEndian_run_noNV2 k u r.el0 r.aarch64 r.aa64el0 r.noAArch32Above i.1.1.2.1.1.2.2
    unfold Translate.runVal
    rw [h]
    change some (LdstKit.BigEnd.bigEnd0 u.regs) = some false
    rw [hr]
    have le : LdstKit.BigEnd.bigEnd0 CntbRegistry.start.regs = false := by decide +kernel
    cases z <;> exact congrArg some le

theorem mem_setup (m b see z) (hr : u.regs = regsAt m b see z CntbRegistry.start.regs) :
    Mem.Store.MemPremises u := by
  have h := CntbRegistry.mem
  refine ⟨?_,?_,?_⟩
  · rw [hr]; cases z <;> exact h.lse2
  · rw [hr]; cases z <;> exact h.noMTE2
  · obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (CntbRegistry.ram.cfg 0#64)
    obtain ⟨_,facts⟩ := Translate.Proof.cfgAt_facts ((cfg_setup m b see z hr 0#64).trans hc)
    obtain ⟨_,old⟩ := Translate.Proof.cfgAt_facts hc
    have r := (inv_setup m b see z hr []).1.1.1.1.user
    have ha := h.noAlignCheck
    rw [alignmentEnforced_of_regime CntbRegistry.ready.el0 CntbRegistry.ready.noAArch32Above old.v1 old.regime] at ha
    rw [alignmentEnforced_of_regime r.el0 r.noAArch32Above facts.v1 facts.regime,hr]
    cases z <;> exact ha

theorem ram (m b) (hr : u.regs = (dispatched m b).regs) (hm : u.mem = (start m b).mem) :
    DataMemoryBacked u := ram_setup m b 1960 none hr hm

theorem mem (m b) (hr : u.regs = (dispatched m b).regs) : Mem.Store.MemPremises u :=
  mem_setup m b 1960 none hr

end
end IsaWitness.Chip.GB10.Ld1bRegistry
