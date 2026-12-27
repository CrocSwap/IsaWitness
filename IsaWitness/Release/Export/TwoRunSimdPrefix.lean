/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.SimdBank
public import IsaWitness.Release.Export.KitLdpPostDefs
import IsaWitness.Release.Export.KitLdpPost
import IsaWitness.Release.Export.KitLoadU
import IsaWitness.Release.Export.DrawsPure

/-! Loads and stores of vector registers, around the transfer itself. Before it: the check that vector instructions may run, the
access descriptor and the check of the stack pointer (`singlePrefixRun`, `pairPrefixRun`). After it: the base register that is
written back (`exitRun`). The state between the parts is the one the program really reaches, with its draws. -/
@[expose] public noncomputable section
namespace IsaWitness.Std.Simd
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Release.Export IsaWitness.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Forms.Impl.Forms.AddSubShift (writeX64)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

private theorem descriptorRun (op : MemOp) (rn : BitVec 5) (nt tc : Bool)
    (k : AccessDescriptor → BitVec 64 → Prog) (s : State)
    (sp : rn.toNat = 31 → spBad s.regs = false) :
    ∃ st D, st.regs = s.regs ∧ st.mem = s.mem ∧
      (IsaWitness.Forms.Impl.Mem.accASIMDProg op nt tc fun acc => baseProg rn (k acc)).run s =
        (k (IsaWitness.Forms.Impl.Mem.accASIMD0 op nt tc D st.regs) (baseVal rn st.regs)).run st := by
  obtain ⟨D, a, ha, ea, ma⟩ :=
    run_choose 769 _ DrawsPure.pure_AccessDescriptor s
  obtain ⟨b, hb, eb, mb⟩ := run_skip IsaWitness.Forms.Impl.Mem.accVectorSites a
  obtain ⟨c, hc, ec, mc⟩ := KitLdpPost.run_baseProg rn b (fun h => by rw [eb, ea]; exact sp h)
  refine ⟨c, D, ec.trans (eb.trans ea), mc.trans (mb.trans ma), ?_⟩
  unfold IsaWitness.Forms.Impl.Mem.accASIMDProg
  rw [ha, hb, run_peek, hc, ec]

theorem singlePrefixRun (i j : Nat) (op : MemOp) (rn : BitVec 5) (tc : Bool)
    (k : AccessDescriptor → BitVec 64 → Prog) (s : State) (enabled : Enabled s)
    (sp : rn.toNat = 31 → spBad s.regs = false) :
    ∃ st D, st.regs = s.regs ∧ st.mem = s.mem ∧
      (vectorImmediatePrefix i j op rn tc k).run s =
        (k (IsaWitness.Forms.Impl.Mem.accASIMD0 op false tc D st.regs) (baseVal rn st.regs)).run st := by
  unfold vectorImmediatePrefix vectorMemoryBaseProg
  generalize hx : Prog.bump i _ = p
  obtain ⟨u, hu, eu, mu⟩ := enabled.checkFpen p
  change (IsaWitness.Forms.Impl.SimdAccess.checkFpen p).run s = _ at hu
  rw [hu, ← hx]
  obtain ⟨a, ha, ea, ma⟩ := run_bump i u
  obtain ⟨b, hb, eb, mb⟩ := run_bump j a
  rw [ha, hb]
  obtain ⟨st, D, er, em, run⟩ := descriptorRun op rn false tc k b
    (fun h => by rw [eb, ea, eu]; exact sp h)
  exact ⟨st, D, er.trans (eb.trans (ea.trans eu)), em.trans (mb.trans (ma.trans mu)), run⟩

theorem pairPrefixRun (m : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) (s : State) (enabled : Enabled s)
    (sp : rn.toNat = 31 → spBad s.regs = false) :
    ∃ st D, st.regs = s.regs ∧ st.mem = s.mem ∧
      (pairPrefix m op rn k).run s =
        (k (IsaWitness.Forms.Impl.Mem.accASIMD0 op m.nonTemp (m.writeback || rn.toNat != 31)
          D st.regs) (baseVal rn st.regs)).run st := by
  unfold pairPrefix
  generalize hx : IsaWitness.Forms.Impl.BtiStep.bumps m.sites _ = p
  obtain ⟨u, hu, eu, mu⟩ := enabled.checkFpen p
  change (IsaWitness.Forms.Impl.SimdAccess.checkFpen p).run s = _ at hu
  rw [hu, ← hx]
  obtain ⟨a, ha, ea, ma⟩ := KitLoad.bumps_run m.sites u
  rw [ha]
  obtain ⟨st, D, er, em, run⟩ := descriptorRun op rn m.nonTemp (m.writeback || rn.toNat != 31)
    k a (fun h => by rw [ea, eu]; exact sp h)
  exact ⟨st, D, er.trans (ea.trans eu), em.trans (ma.trans mu), run⟩

/-- Base writeback is independent of the bits written to a vector destination. -/
def writeBase (wb : Bool) (rn : BitVec 5) (addr : BitVec 64) (r : Regs) : Regs :=
  if wb then
    if rn.toNat = 31 then {r with SP_EL0 := addr} else writeX64 rn addr r
  else r

theorem exitRun (m : VectorPairAddressing) (rn : BitVec 5) (addr : BitVec 64)
    (s : State) (idle : Register.SPESampleInFlight.get s.regs = false) :
    ∃ t, (vectorPairExit m rn addr).run s = .ok () t ∧
      t.mem = s.mem ∧ t.regs = writeBase m.writeback rn addr s.regs := by
  unfold vectorPairExit writeBase
  split
  · split
    · unfold setSP speSIMDFPTail
      rw [run_setRegs, run_test]
      refine ⟨{ s with regs := { s.regs with SP_EL0 := addr } }, ?_, rfl, rfl⟩
      have hi : Register.SPESampleInFlight.get ({ s.regs with SP_EL0 := addr }) = false := idle
      rw [hi]
      rfl
    · unfold setX speSIMDFPTail
      rw [run_setRegs, run_test]
      refine ⟨{ s with regs := writeX64 rn addr s.regs }, ?_, rfl, rfl⟩
      have hi : Register.SPESampleInFlight.get (writeX64 rn addr s.regs) = false := by
        unfold writeX64
        split <;> exact idle
      rw [hi]
      rfl
  · unfold speSIMDFPTail
    rw [run_test, idle]
    exact ⟨s, rfl, rfl, rfl⟩

end IsaWitness.Std.Simd
end
