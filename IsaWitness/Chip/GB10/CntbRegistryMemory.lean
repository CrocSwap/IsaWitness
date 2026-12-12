/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRegistryInv
public import IsaWitness.Chip.GB10.CntbRegistered
public import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.DataMemory

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Chip.GB10.S3StoreOkSat
namespace IsaWitness.Chip.GB10.CntbRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
public section

theorem ram : DataMemoryBacked start := by
  have hb := MappedRW.dataBacked
  refine ⟨fun va => (same_cfg va).symm ▸ hb.cfg va, ?_, ?_, ?_, ?_⟩
  · intro va c hc
    exact hb.walkBacked va c ((same_cfg va).symm.trans hc)
  · intro va c hc
    exact hb.pageBacked va c ((same_cfg va).symm.trans hc)
  · intro va c hc a hf hw alt ha pa attrs ng gp ho va2 c2 hc2
    exact hb.tablesProtected va c ((same_cfg va).symm.trans hc) a hf hw alt ha pa attrs ng gp ho
      va2 c2 ((same_cfg va2).symm.trans hc2)
  · intro k
    have h := bigEndian_run_noNV2 k start ready.el0 ready.aarch64 ready.aa64el0 ready.noAArch32Above
      (inv []).1.1.2.1.1.2.2
    unfold Translate.runVal
    rw [h]
    change some (LdstKit.BigEnd.bigEnd0 start.regs) = some false
    exact congrArg some (by decide +kernel : LdstKit.BigEnd.bigEnd0 start.regs = false)

theorem mem : Mem.Store.MemPremises start := by
  refine ⟨MappedRW.memPremises.lse2,MappedRW.memPremises.noMTE2,?_⟩
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (ram.cfg 0#64)
  obtain ⟨_,facts⟩ := Translate.Proof.cfgAt_facts hc
  obtain ⟨_,old⟩ := Translate.Proof.cfgAt_facts ((same_cfg 0#64).symm.trans hc)
  have h := MappedRW.memPremises.noAlignCheck
  rw [alignmentEnforced_of_regime (t := MappedRW.st false) rfl ready.noAArch32Above old.v1 old.regime] at h
  rw [alignmentEnforced_of_regime ready.el0 ready.noAArch32Above facts.v1 facts.regime]
  exact h

/-- One state witnesses the hypotheses of the selected execution bridge and
a successful decode of the admitted CNTB word. -/
theorem bridge_sat :
    ∃ (q : Query) (s t : State),
      (∀ p ∈ patterns, p.active q.word q.floor → Ready p.descriptor s) ∧
      ExecInv s s ∧ (∀ W, ExecInvW W s s) ∧ DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧
      s.regs.PSTATE.nRW = 0#1 ∧ (decoder Empty).select q = some cntbKey ∧
      q.word = 0x0420e3e0#32 ∧ t.regs.gpr[0] = 16#64 ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc q.word : SailM Unit) s = .ok () t := by
  obtain ⟨t,x0,runOk⟩ := decoded
  exact ⟨query,start,t,query_ready,(inv []).1,inv,ram,mem,ready.aarch64,registered.1,rfl,x0,runOk⟩

end
end IsaWitness.Chip.GB10.CntbRegistry
