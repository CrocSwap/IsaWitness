/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.VectorLogical.Table0

/-! Boolean control inputs to AdvSIMD access, vector length setup and writeback. -/
@[expose] public section
namespace IsaWitness.Forms.TwoRun.Simd
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl SimdAccess
open IsaWitness.Std (featureAt)
set_option autoImplicit false

structure View where
  el2 : Bool
  el3 : Bool
  ns : Bool
  sel2 : Bool
  allowed : Bool
  vhe : Bool
  host : Bool
  streamingMode : Bool
  a32 : Bool
  el0 : Bool
  sve : Bool
  block1 : Bool → Bool
  block2 : Bool → Bool
  block3 : Bool → Bool
  fpen : Bool
  deny1 : Bool
  deny2 : Bool
  tfp : Bool
  deny3 : Bool
  undef3 : Bool
  fa64 : Bool
  full1 : Bool
  full2 : Bool
  full3 : Bool

noncomputable def view (r : Regs) : View :=
  ⟨hasEL2 r, hasEL3 r, nonSecure r, secureEL2 r, secureEL2Allowed r,
    featureAt r .FEAT_VHE, hostBits r, streaming r, featureAt r .FEAT_AA32EL0,
    VectorEnable.el0A32 r, featureAt r .FEAT_SVE,
    fun b => VectorEnable.el1Blocked b r, fun b => VectorEnable.el2Blocked b r,
    fun b => VectorEnable.el3Blocked b r, el2TrapUsesFpen r, el1FpenDisabled r,
    el2TrapFpenDisabled r, el2TrapTfp r, el3TrapEnabled r, el3TrapUndefined r,
    featureAt r .FEAT_SME_FA64, fullA64El1 r, fullA64El2 r, fullA64El3 r⟩

def View.active (v : View) : Bool :=
  if v.el2 then
    if v.el3 then
      if v.ns then true else if v.sel2 then v.allowed else false
    else true
  else false

def View.isHost (v : View) : Bool :=
  if v.vhe then if v.active then v.host else false else false

def View.full (v : View) : Bool :=
  v.fa64 && (v.isHost || v.full1) && (!v.active || v.full2) && (!v.el3 || v.full3)

/-- Permission to complete an AdvSIMD operation without an access trap. -/
def Granted (v : View) : Prop :=
  (v.isHost = false → v.deny1 = false) ∧
  (v.active = true → (if v.fpen then v.deny2 else v.tfp) = false) ∧
  (v.el3 && v.deny3) = false ∧ (v.streamingMode = true → v.full = true)

open IsaWitness.Std (Prog)

/-- Closure operations shared by the one-run success and two-run pairing proofs. -/
structure PathClosed (v : View) (P : Prog → Prop) : Prop where
  test : ∀ (f : View → Bool) {a b : Prog}, (f v = true → P a) → (f v = false → P b) →
    P (testRegs (fun r => f (view r)) a b)
  bump : ∀ {site p}, P p → P (.bump site p)

end IsaWitness.Forms.TwoRun.Simd
