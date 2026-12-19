/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SimdQuery

public section
namespace IsaWitness.Forms.TwoRun.Simd
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl SimdAccess
open IsaWitness.Std (Prog)
set_option autoImplicit false
variable {er : Event → Event} {S T : SLab} {v : View} (hocc : SInvOccIndep S.sinv)
  (hv : ∀ s, S.sinv s → view s.regs = v)

include hv hocc
private theorem el0Query {k : Bool → Prog} (hk : ∀ b, SProgPair er S S T (k b) (k b)) :
    SProgPair er S S T (VectorEnable.askEL0Mode k) (VectorEnable.askEL0Mode k) := by
  let p := testRegs (fun r => IsaWitness.Std.featureAt r .FEAT_AA32EL0)
    (.bump 8 (testRegs VectorEnable.el0A32 (k true) (k false))) (k false)
  have hp : SProgPair er S S T p p :=
    selectCase hv View.a32
      (fun _ => spair_bump hocc (selectCase hv View.el0 (fun _ => hk true) (fun _ => hk false)))
      (fun _ => hk false)
  exact selectCase hv View.el3 (fun _ => spair_bump hocc (spair_bumps hocc [487,488] hp))
    (fun _ => spair_bumps hocc [487,488] hp)

private theorem modeQuery (stream : Bool) {k : Bool → Prog}
    (hk : ∀ b, SProgPair er S S T (k b) (k b)) :
    SProgPair er S S T (VectorEnable.queryMode stream k) (VectorEnable.queryMode stream k) := by
  let c3 := testRegs (fun r => hasEL3 r && VectorEnable.el3Blocked stream r) (k false) (k true)
  have h3 : SProgPair er S S T c3 c3 :=
    selectCase hv (fun x => x.el3 && x.block3 stream) (fun _ => hk false) (fun _ => hk true)
  let c2 := askEL2 fun active =>
    if active then testRegs (VectorEnable.el2Blocked stream) (k false) c3 else c3
  have h2 : SProgPair er S S T c2 c2 := by
    apply el2Query hocc hv
    cases v.active
    · exact h3
    · exact selectCase hv (fun x => x.block2 stream) (fun _ => hk false) (fun _ => h3)
  let c1 := askHost fun host =>
    if host then c2 else testRegs (VectorEnable.el1Blocked stream) (k false) c2
  have h1 : SProgPair er S S T c1 c1 := by
    apply hostQuery hocc hv
    cases v.isHost
    · exact selectCase hv (fun x => x.block1 stream) (fun _ => hk false) (fun _ => h2)
    · exact h2
  unfold VectorEnable.queryMode
  refine spair_bump hocc (el0Query hocc hv fun b => ?_)
  cases b
  · exact h1
  · exact hk false

theorem enableQuery {k : Bool → Prog} (hk : ∀ b, SProgPair er S S T (k b) (k b)) :
    SProgPair er S S T (VectorEnable.askEnabled k) (VectorEnable.askEnabled k) :=
  selectCase hv View.streamingMode (fun _ => modeQuery hocc hv true hk)
    (fun _ => selectCase hv View.sve (fun _ => modeQuery hocc hv false hk) (fun _ => hk false))

theorem lengthPair (stream : Bool) {p : Prog} (hp : SProgPair er S S T p p) :
    SProgPair er S S T (SimdLength.lengthSetup stream p) (SimdLength.lengthSetup stream p) := by
  unfold SimdLength.lengthSetup
  refine spair_bump hocc (hostQuery hocc hv ?_)
  apply hostQuery hocc hv
  cases v.isHost
  · exact el2Query hocc hv (k := fun _ => p) hp
  · exact hp

end IsaWitness.Forms.TwoRun.Simd
