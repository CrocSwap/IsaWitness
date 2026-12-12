/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Chip.GB10.S3StoreByteCrossValueSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import IsaWitness.Std.Arch.Translate.Internal.Facts
import all IsaWitness.Chip.GB10.SplitStoreScope
import all IsaWitness.Chip.GB10.SplitStoreLanes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.SplitStore
open S3StoreOkSat S3StoreByteCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem highAfter {t : State} {lo : BitVec (8 * 8)}
    (h : StorePost s1 (translate c1 (memOf s1) (accessOf dacc true) 0xff8#64) c1.ee 8 lo t) :
    InScope t 0x1000#64 dacc c1 ∧
    ∀ alt ∈ (translate c1 (memOf t) (accessOf dacc true) 0x1000#64).alts,
      (∃ k l, alt.outcome = .fault k l) ∧ alt.update = none := by
  obtain ⟨a, ha, pa, attrs, ng, gp, outcome, regs, mem, _⟩ := h
  obtain ⟨⟨_, _, _, he⟩, hu⟩ := lowAlt ha
  rw [he] at outcome
  cases outcome
  rw [hu] at mem
  change t.mem = storeBytes s1.mem 0x20ff8 lo at mem
  have eq : translate c1 (memOf t) (accessOf dacc true) 0x1000#64 =
      translate c1 L (accessOf dacc true) 0x1000#64 := by
    apply readSetLocal
    intro x hx k hk
    have hlow := highBad.1
    unfold lowReads at hlow
    have bound := of_decide_eq_true (List.all_eq_true.mp hlow x hx)
    have same := storeBytes_getElem?_out s1.mem 0x20ff8 lo (x+k) (by intro i hi; omega)
    have e : t.mem[x+k]? = s1.mem[x+k]? := by rw [mem]; exact same
    rw [show L = memOf s1 from (MappedRW.memOf_st (u := false)).symm]
    unfold memOf
    simp only [Std.ExtHashMap.getD_eq_getD_getElem?, e]
  refine ⟨inScope_transport highScope regs ?_ ?_, ?_⟩
  · rw [eq, MappedRW.memOf_st]
  · rw [mem]
    exact Cycle.storeBytes_isSome _ _ _
  · rw [eq]
    intro alt hm
    have bad := List.all_eq_true.mp highBad.2 alt hm
    unfold stops at bad
    cases ho : alt.outcome with
    | fault k l =>
      rw [ho] at bad
      exact ⟨⟨k,l,rfl⟩, Option.isNone_iff_eq_none.mp bad⟩
    | ok => rw [ho] at bad; cases bad
end IsaWitness.Chip.GB10.SplitStore
