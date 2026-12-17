/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.GprScope
public import IsaWitness.Release.TwoRun.CycleFetchPair

/-!
# `Release.TwoRun.FetchReadyFrame`: `FetchReady` and `Debug.Off` kept by SEE and GPR writes

* `fetchReady_seeSet` / `fetchReady_writeX64`: `FetchReady pubMem` is kept by a `SEE` write of any
  value and by an `X[d]` write (`writeX64`).
* `debugOff_seeSet'` / `debugOff_writeX64'`: `Debug.Off` is kept by the same writes with no further
  premise (the debug and profiling queries read neither register: `SeeScope.off_See`,
  `GprScope.debugOff_gpr`), superseding `CoreFrameOff`'s versions.
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.WKeep (W)
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
open IsaWitness.Release.TwoRun.GprScope (gprAll)
set_option autoImplicit false

/-- The general registers after `writeX64 d x` over `r`. -/
def gprOf (d : BitVec 5) (x : BitVec 64) (r : Regs) : Vector (BitVec 64) 31 :=
  if d.toNat = 31 then r.gpr else r.gpr.setIfInBounds d.toNat x

theorem writeX64_gprOf (d : BitVec 5) (x : BitVec 64) (r : Regs) :
    Forms.Impl.Forms.AddSubShift.writeX64 d x r = { r with gpr := gprOf d x r } := by
  unfold Forms.Impl.Forms.AddSubShift.writeX64 gprOf
  split <;> rfl

theorem writeX64_W (s : State) (d : BitVec 5) (x : BitVec 64) :
    { s with regs := Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } =
      W gprAll (gprOf d x s.regs) s := by
  rw [writeX64_gprOf]; rfl

theorem debugOff_seeSet' {s : State} (v : Int) (h : Debug.Off s) :
    Debug.Off { s with regs := Register.SEE.set v s.regs } :=
  haveI := IsaWitness.Std.SveV1.stepSupplier
  IsaWitness.Std.UserView.SeeScope.off_See v h

theorem debugOff_writeX64' {s : State} (d : BitVec 5) (x : BitVec 64) (h : Debug.Off s) :
    Debug.Off { s with regs := Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  rw [writeX64_W]
  exact GprScope.debugOff_gpr _ h

theorem fetchReady_seeSet {pubMem : Nat → Prop} {s : State} (v : Int)
    (hF : FetchReady pubMem s) :
    FetchReady pubMem { s with regs := Register.SEE.set v s.regs } := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hc : ∀ va,
      cfgAt { s with regs := fetchInstrRegs (Register.SEE.set v s.regs) none } va =
        cfgAt { s with regs := fetchInstrRegs s.regs none } va :=
    cfgAt_set_see { s with regs := fetchInstrRegs s.regs none } v
  refine {
    aligned := hF.aligned
    a64 := hF.a64
    legal := hF.legal
    el0 := hF.el0
    no32 := hF.no32
    secValid := hF.secValid
    nonSecure := hF.nonSecure
    ssOff := hF.ssOff
    mdeOff := hF.mdeOff
    hdeOff := hF.hdeOff
    tlbOff := hF.tlbOff
    rmeOff := hF.rmeOff
    lse2On := hF.lse2On
    tables := fun va c acc hcv => hF.tables va c acc ((hc va).symm.trans hcv)
    inScope := by
      obtain ⟨acc, c, pa, upd, hacc, hty, hreg, hI, htr, hbytes⟩ := hF.inScope
      exact ⟨acc, c, pa, upd,
        (IsaWitness.Std.UserView.SeeScope.ifetchAcc_See s v).trans hacc, hty, hreg,
        IsaWitness.Std.UserView.SeeScope.inScope_See v hI, htr, hbytes⟩ }

theorem fetchReady_writeX64 {pubMem : Nat → Prop} {s : State} (d : BitVec 5) (x : BitVec 64)
    (hF : FetchReady pubMem s) :
    FetchReady pubMem { s with regs := Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hc : ∀ va, cfgAt (W gprAll (gprOf d x s.regs)
      { s with regs := fetchInstrRegs s.regs none }) va =
      cfgAt { s with regs := fetchInstrRegs s.regs none } va := by
    intro va
    have e : W gprAll (gprOf d x s.regs) { s with regs := fetchInstrRegs s.regs none } =
        { s with
          regs := Forms.Impl.Forms.AddSubShift.writeX64 d x (fetchInstrRegs s.regs none) } := by
      rw [writeX64_gprOf]; rfl
    rw [e]
    exact cfgAt_writeX64 { s with regs := fetchInstrRegs s.regs none } d x va
  rw [writeX64_W]
  refine {
    aligned := hF.aligned
    a64 := hF.a64
    legal := hF.legal
    el0 := hF.el0
    no32 := hF.no32
    secValid := hF.secValid
    nonSecure := hF.nonSecure
    ssOff := hF.ssOff
    mdeOff := hF.mdeOff
    hdeOff := hF.hdeOff
    tlbOff := hF.tlbOff
    rmeOff := hF.rmeOff
    lse2On := hF.lse2On
    tables := fun va c acc hcv => hF.tables va c acc ((hc va).symm.trans hcv)
    inScope := by
      obtain ⟨acc, c, pa, upd, hacc, hty, hreg, hI, htr, hbytes⟩ := hF.inScope
      exact ⟨acc, c, pa, upd, (GprScope.ifetchAcc_gpr s _).trans hacc, hty, hreg,
        GprScope.inScope_gpr _ (hc _) hI, htr, hbytes⟩ }

end IsaWitness.Release.TwoRun
