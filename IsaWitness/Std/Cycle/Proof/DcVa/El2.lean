module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import IsaWitness.Std.Model.Agree
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3RctxStep
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Arch.Exception.Internal.Run

public import IsaWitness.Std.Cycle.Proof.DcVa.Defs

/-! # EL2Enabled query bind and the system-access trap step for the DC/IC drivers (copied from burn-5 sysport S3SysQB; drop when that lands) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime

open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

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



/-- **Query bind.** The continuation of `EL2Enabled()` gets the tested value as `el2At sX.regs = v`. -/
theorem g_bind_el2Enabled {Is' Iw E : State → Prop} {W : Footprint} {sX : State} {β : Type} {k : Bool → SailM β}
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

theorem g_systemAccessTrap_any {Is Iw : State → Prop} (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (target : BitVec 2) (ec : Int) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hTarget : ∀ u, ExecInvW W sX u → target = 1#2 ∨ (target = 2#2 ∧ (Regime.el2Enabled u).1 = true)) :
    G (ExecInvW W sX) Is Iw (ExcTakenDone W sX) (AArch64_SystemAccessTrap target ec) := fun u hu => by
  have hEW := (execInv_iff.1 (execInvW_iff.1 hu).1).1
  have hT := hTarget u hu
  have hel : target = 1#2 ∨ target = 2#2 := hT.elim Or.inl (fun h2 => Or.inr h2.1)
  obtain ⟨tE, rec, hrun, hEp, _, hNoFar, hRec, _, hEdscr⟩ :=
    systemAccessTrap_call_from_s target ec u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW hu) hEc hT
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 hu hel hEp hNoFar hRec hEdscr)

set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic|
  (ev_head AArch64_SystemAccessTrap; refine g_systemAccessTrap_any hFp ha64 _ _ ?_ ?_ <;> first | decide | sys_trap_side))
set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| sys_el2_bind)

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
