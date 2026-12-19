/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.AndPair
public import IsaWitness.Release.Export.TwoRunSimdAnd
import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
import IsaWitness.ModelIface.Core.Export.RealCarrier

public section
namespace IsaWitness.Release.Export.TwoRunSimd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Release.TwoRun.Simd
open IsaWitness.Forms.Impl.Forms.VectorLogical.And
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

export _root_.IsaWitness.Release.TwoRun.Simd (and_pair)

private theorem ready_z {f : Form} (hr : UserReady f start) (v : BitVec 2048) :
    UserReady f { start with regs := SimdReg.updateZ 1 v start.regs } := by
  obtain ⟨a,b,c,d,e,g,j,k,⟨m,n,o,p,q,r,⟨u,w,y,z⟩⟩⟩ := hr
  exact ⟨a,b,c,d,e,g,j,k,⟨m,n,o,p,q,r,⟨u,w,y,z⟩⟩⟩

private theorem enabled_z (i : Int) (v : BitVec 2048) :
    Enabled i { start with regs := SimdReg.updateZ 1 v start.regs } := by
  obtain ⟨hb, ⟨⟨a,b,c,d⟩,e⟩⟩ := mapped_enabled i
  exact ⟨hb, ⟨⟨a,b,c,d⟩,e⟩⟩

/-- Synthetic inputs vary Z1 freely with the full public memory and Z3 low
alias still public. The invariant keeps the original memory and EL. -/
theorem vector_inputs (a b : BitVec 2048) :
    ∃ (S : SLab) (s t : State),
      s = { start with regs := SimdReg.updateZ 1 a start.regs } ∧
      t = { start with regs := SimdReg.updateZ 1 b start.regs } ∧
      s.regs._Z[1] = a ∧ t.regs._Z[1] = b ∧
      (∀ i d, Stable S i d) ∧ (∀ l ∈ controls, l ∈ S.lab.pub) ∧
      Loc.vlow 3 ∈ S.lab.pub ∧
      (∀ f, UserReady f start → UserReady f s ∧ UserReady f t) ∧
      (∀ i, Enabled i s ∧ Enabled i t) ∧ SLow S s t := by
  let ls := controls ++ [.field ._PC, .bInt .SEE, .z 3, .vlow 3]
  let L : Lab := ⟨ls, fun _ => True, fun r => r.PSTATE.EL = start.regs.PSTATE.EL⟩
  let S : SLab := ⟨L, fun s => s.mem = start.mem⟩
  let mk := fun v => { start with regs := SimdReg.updateZ 1 v start.regs }
  refine ⟨S, mk a, mk b, rfl, rfl, ?_, ?_, ?_, fun l hl => List.mem_append_left _ hl,
    by decide, fun _ hr => ⟨ready_z hr a, ready_z hr b⟩,
    fun i => ⟨enabled_z i a, enabled_z i b⟩,
    ⟨⟨?_, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  · simp [mk, SimdReg.updateZ]
  · simp [mk, SimdReg.updateZ]
  · intro i d
    exact ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  · intro l hl
    have miss : ∀ w ∈ [Loc.z 1], w.overlaps l = false := by
      have all : ∀ k ∈ ls, ∀ w ∈ [Loc.z 1], w.overlaps k = false := by decide
      exact all l hl
    exact IsaWitness.Forms.TwoRun.agree_frames_pair
      (_root_.IsaWitness.Std.SimdReg.updateZ_frames 1 a)
      (_root_.IsaWitness.Std.SimdReg.updateZ_frames 1 b) miss
      (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
        (r := start.regs)) l (List.mem_singleton_self _)

theorem w_and_pair :
    ∃ (real : Type) (_ : SailReal real) (_ : Event → Event) (S : SLab)
      (x : Fields) (_ : Int) (s t : State),
      Stable S form.seeIndex (dst x) ∧ (∀ l ∈ controls, l ∈ S.lab.pub) ∧
      UserReady form s ∧ UserReady form t ∧
      Enabled form.seeIndex s ∧ Enabled form.seeIndex t ∧ SLow S s t := by
  obtain ⟨R, ⟨inst⟩⟩ := IsaWitness.ModelIface.Core.Export.realCarrier
  obtain ⟨S, s, t, _, _, _, _, h, hp, _, hr, he, hs⟩ := vector_inputs 1 2
  exact ⟨R, inst, id, S, ⟨1, 1, 1, 3⟩, 4096, s, t, h _ _, hp,
    (hr _ and_ready).1, (hr _ and_ready).2, (he _).1, (he _).2, hs⟩

end IsaWitness.Release.Export.TwoRunSimd
