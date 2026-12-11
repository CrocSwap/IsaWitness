module

public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRunT
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbeT
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRunT
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Model.Agree

/-!
# Generator path facts: the tested `EL2Enabled()` value

Under `ExecInvW W sX`, `EL2Enabled()` returns `el2At` of the current registers (`el2Enabled_fst_of_execInvW`),
and `el2At` reads only `FeatureImpl` and `SCR_EL3`, both entry reads that `ExecInv` keeps equal to `sX`. So the
value a program tests is `el2At sX.regs`, a fact about the fixed cycle start: `g_bind_el2Enabled` gives the
continuation that equation, taken from the run.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
open IsaWitness.Std.Regime

public section

theorem el2At_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    SimdAccess.el2At u.regs = SimdAccess.el2At sX.regs := by
  have hA := hI.1.2
  have hF : sX.regs.FeatureImpl = u.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hA (.field .FeatureImpl) (by rw [Exception.Iesb.entryReadLocs_eq]; decide))
    simpa [Loc.copy] using this
  have hS : sX.regs.bank_BitVec_64 .SCR_EL3 = u.regs.bank_BitVec_64 .SCR_EL3 :=
    agree_b64 hA .SCR_EL3 (by rw [Exception.Iesb.entryReadLocs_eq]; decide)
  unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure SimdAccess.secureEL2
    SimdAccess.secureEL2Allowed
  simp only [← featureAt_congr hF, Register.SCR_EL3, Regs.ref_BitVec_64, hS]

theorem el2Enabled_fst_eq_start {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) :
    (Regime.el2Enabled u).1 = SimdAccess.el2At sX.regs :=
  (el2Enabled_fst_of_execInvW hI).trans (el2At_of_execInvW hI)

variable {Is' Iw E : State → Prop}

/-- **Query bind.** The continuation of `EL2Enabled()` gets the tested value as `el2At sX.regs = v`. -/
theorem g_bind_el2Enabled {W : Footprint} {sX : State} {β : Type} {k : Bool → SailM β}
    (hk : ∀ v, SimdAccess.el2At sX.regs = v → G (ExecInvW W sX) Is' Iw E (k v)) :
    G (ExecInvW W sX) Is' Iw E (ArmFull.Functions.EL2Enabled () >>= k) := by
  unfold G; intro s hs
  have hrun := el2Enabled_run s
  show RunOK2 Is' Iw E (EStateM.bind (ArmFull.Functions.EL2Enabled ()) k s)
  simp only [EStateM.bind, hrun]
  refine hk _ (el2Enabled_fst_eq_start hs).symm _ ?_
  exact sI_same s _ (el2Enabled_regs s) (el2Enabled_memG s) (el2Enabled_tagsG s) hs

/-- The trap-to-EL2 target side goal, from the tested value. -/
theorem trapTarget_of_el2 {W : Footprint} {sX : State} (h : SimdAccess.el2At sX.regs = true) :
    ∀ u, ExecInvW W sX u → (2#2 : BitVec 2) = 1#2 ∨ ((2#2 : BitVec 2) = 2#2 ∧ (Regime.el2Enabled u).1 = true) :=
  fun _ hu => Or.inr ⟨rfl, (el2Enabled_fst_eq_start hu).trans h⟩

end

end IsaWitness.Std.Cycle.Proof.SysGen
