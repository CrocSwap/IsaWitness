/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SimdQuery
public section
namespace IsaWitness.Forms.TwoRun.Simd
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl SimdAccess
open IsaWitness.Std (Prog State)
set_option autoImplicit false
variable {v : View} {P : Prog → Prop} (C : PathClosed v P)
include C
theorem fullPath {k : Bool → Prog} (hk : P (k v.full)) :
    P (askFullA64 k) := by
  let last := testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)
  have lastOk (a : v.fa64 = true) (b : (v.isHost || v.full1) = true)
      (c : (!v.active || v.full2) = true) : P last := by
    refine C.test (fun x => !x.el3 || x.full3) (fun d => ?_) (fun d => ?_) <;>
      simpa only [View.full, a, b, c, d, Bool.true_and] using hk
  let mid := askEL2 fun active => if active then testRegs fullA64El2 last (k false) else last
  have midOk (a : v.fa64 = true) (b : (v.isHost || v.full1) = true) :
      P mid := by
    apply el2Path C
    cases c : v.active
    · exact lastOk a b (by simp [c])
    · exact C.test View.full2 (fun d => lastOk a b (by simp [d]))
        (fun d => by simpa [View.full,c,d] using hk)
  refine C.test View.fa64 (fun a => ?_) (fun a => by simpa [View.full,a] using hk)
  apply hostPath C
  cases b : v.isHost
  · exact C.test View.full1 (fun c => midOk a (by simp [c]))
      (fun c => by simpa [View.full,b,c] using hk)
  · exact midOk a (by simp [b])

private theorem fpControls {body : Prog}
    (h1 : v.isHost = false → v.deny1 = true →
      P (fpTrap EL1))
    (h2 : v.active = true → (if v.fpen then v.deny2 else v.tfp) = true →
      P (fpTrap EL2))
    (hu : (v.el3 && v.deny3) = true → v.undef3 = true →
      P (.raise (fun _ => exception.Error_Undefined ())))
    (h3 : (v.el3 && v.deny3) = true → v.undef3 = false →
      P (fpTrap EL3))
    (hb : P body) :
    P (checkFpen body) := by
  have he : P (checkEL3 body) :=
    C.test (fun x => x.el3 && x.deny3)
      (fun a => C.test View.undef3
        (hu a) (h3 a)) (fun _ => hb)
  have hc : P (checkCptr body) := by
    unfold checkCptr
    apply el2Path C (k := afterEL2Query body)
    cases a : v.active
    · exact he
    · exact C.test View.fpen
        (fun b => C.bump (C.test View.deny2
          (fun c => h2 a (by simp [b,c])) (fun _ => he)))
        (fun b => C.test View.tfp (fun c => h2 a (by simp [b,c])) (fun _ => he))
  unfold checkFpen
  apply hostPath C
  cases a : v.isHost
  · exact C.bump (C.test View.deny1 (h1 a) (fun _ => hc))
  · exact hc

/-- Each trap premise is guarded by the corresponding raw control test.
The EL3 undefined case is separate from the exception call. -/
theorem accessPath {p : Prog}
    (h1 : v.isHost = false → v.deny1 = true →
      P (fpTrap EL1))
    (h2 : v.active = true → (if v.fpen then v.deny2 else v.tfp) = true →
      P (fpTrap EL2))
    (hu : (v.el3 && v.deny3) = true → v.undef3 = true →
      P (.raise (fun _ => exception.Error_Undefined ())))
    (h3 : (v.el3 && v.deny3) = true → v.undef3 = false →
      P (fpTrap EL3))
    (hsm : v.streamingMode = true → v.full = false →
      P streamingTrap)
    (hp : P p) :
    P (checkAdvSimd p) := by
  let body := checkStreaming p
  have hb : P body := by
    refine C.test View.streamingMode (fun a => ?_) (fun _ => hp)
    apply fullPath C
    cases b : v.full
    · exact hsm a b
    · exact hp
  exact fpControls C h1 h2 hu h3 hb
end IsaWitness.Forms.TwoRun.Simd
