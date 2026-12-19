/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Controls
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.TwoRun IsaWitness.Forms.TwoRun

variable {S : SLab} {i : Int} {d : Fin 32} {s t : State}

theorem slow_seen (h : Stable S i d) (hs : SLow S s t) :
    SLow S (seen i s) (seen i t) :=
  slow_setRegs_pub (S := S) (M := S) (g := fun _ => Register.SEE.set i)
    (g' := fun _ => Register.SEE.set i)
    (fun _ => BtiStep.see_frames i) (fun _ => BtiStep.see_frames i)
    (fun a b _ => IsaWitness.Forms.Impl.BtiStep.see_agree i a.regs b.regs)
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => h) (fun _ => h.seeReg _) (fun _ => h.seeReg _)
    h.seeState h.seeState s t hs

theorem slow_sites (ho : SInvOccIndep S.sinv) (ks : List Nat) (hs : SLow S s t) :
    SLow S (BtiStep.bumpsState ks s) (BtiStep.bumpsState ks t) := by
  induction ks generalizing s t with
  | nil => exact hs
  | cons k ks ih =>
    exact ih (s := bumpState k s) (t := bumpState k t)
      (SLow.withOcc ho hs (fun m => m.insert k (m.getD k 0 + 1)))

theorem events_sites (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem slow_access (ho : SInvOccIndep S.sinv) (hp : ∀ l ∈ controls, l ∈ S.lab.pub)
    (hs : SLow S s t) : SLow S (accessEnd s) (accessEnd t) := by
  have ha := sites_agree (r := s.regs) (t := t.regs) (fun l hl => hs.1.regs l (hp l hl))
  unfold accessEnd
  rw [ha.1]
  exact slow_sites ho _ hs

theorem slow_z (h : Stable S i d) (v w : BitVec 2048) (hs : SLow S s t) :
    SLow (S.drop [.z d]) { s with regs := SimdReg.updateZ d v s.regs }
      { t with regs := SimdReg.updateZ d w t.regs } :=
  slow_setRegs (S := S) (M := S.drop [.z d]) (g := fun _ => SimdReg.updateZ d v)
    (g' := fun _ => SimdReg.updateZ d w)
    (fun _ => SimdReg.updateZ_frames d v) (fun _ => SimdReg.updateZ_frames d w)
    (fun _ hl => mem_drop hl) (fun _ h => h)
    (fun _ => h.zReg v _) (fun _ => h.zReg w _) (h.zState v) (h.zState w) s t hs

theorem slow_write {n : Nat} (h : Stable S i d) (hp : ∀ l ∈ controls, l ∈ S.lab.pub)
    (v w : BitVec n) (hs : SLow S s t) :
    SLow (S.drop [.z d]) (writeEnd d v s) (writeEnd d w t) := by
  have ha := sites_agree (r := s.regs) (t := t.regs) (fun l hl => hs.1.regs l (hp l hl))
  have hw : SLow S (bumpState 514 (BtiStep.bumpsState (writeSites s.regs) s))
      (bumpState 514 (BtiStep.bumpsState (writeSites t.regs) t)) := by
    rw [ha.2]
    exact SLow.withOcc h.occ (slow_sites h.occ _ hs) (fun m => m.insert 514 (m.getD 514 0 + 1))
  have hz := slow_z h
    (SimdReg.updatedZValue s.regs._Z[d] v
      (if (activePlan s.regs).1 then lengthAt s.regs else 128)
      (Regime.drawBool 514 (BtiStep.bumpsState (writeSites s.regs) s)))
    (SimdReg.updatedZValue t.regs._Z[d] w
      (if (activePlan t.regs).1 then lengthAt t.regs else 128)
      (Regime.drawBool 514 (BtiStep.bumpsState (writeSites t.regs) t))) hw
  have hr (u : State) : (bumpState 514 (BtiStep.bumpsState (writeSites u.regs) u)).regs =
      u.regs := BtiStep.bumpsState_regs _ _
  rw [hr s, hr t] at hz
  exact hz

theorem events_write {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    (writeEnd d v s).events = s.events := events_sites _ s

end IsaWitness.Release.TwoRun.Simd
