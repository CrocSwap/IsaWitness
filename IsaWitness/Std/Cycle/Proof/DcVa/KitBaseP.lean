/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenP
public import IsaWitness.Std.Cycle.Proof.DcVa.Ops
public import IsaWitness.Std.Cycle.Proof.DcVa.DcOutcomeP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.DcVa.El2
import all IsaWitness.Std.Cycle.Proof.DcVa.Ops
import all IsaWitness.Std.Cycle.Proof.S3EsbStep
import all IsaWitness.Std.Cycle.Proof.S3RctxStep
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall

/-! # Census-shape atoms of the DC / IC leaf drivers (SysInstrErrors item 6)

The `ExecInvP` / projection / `TakenRegs` twins of the DcVa kit atoms that need no step driver: the UNKNOWN /
CACHE_OP draws, VMID / ASID queries, the `EL2Enabled()` query bind, the system-access trap at any `Is`, the X read
and the EL0 `PSTATE` read. Names are the DcVa ones with a `P` suffix. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Regime
open IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem ps_undefSecP (l : ChoiceLabel) : PsP W sX (undefined_SecurityState l ()) :=
  ps_of_sameP (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)
theorem ps_undefCacheP (l : ChoiceLabel) : PsP W sX (undefined_CacheRecord l ()) :=
  ps_of_sameP (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)
theorem ps_cacheOpP (c : CacheRecord) : PsP W sX (CACHE_OP c) :=
  ps_of_sameP (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)
theorem ps_unkShareP : PsP W sX (__UNKNOWN_Shareability ()) := ps_of_sameP (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)
theorem ps_unkFullP : PsP W sX (__UNKNOWN_FullAddress ()) := ps_of_sameP (fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩)

private theorem g_of_dqP {Iw E : State → Prop} {α : Type} {m : SailM α} (h : DQ W sX m) :
    G (ExecInvP W sX) (ExecInvP W sX) Iw E m := fun s hs => by
  obtain ⟨v, t, hr, hf⟩ := h s hs.1
  rw [hr]; exact execInvP_same hf.1 hf.2.1 hf.2.2.2.2.2.2 hs
theorem g_vmidP {Iw E : State → Prop} : G (ExecInvP W sX) (ExecInvP W sX) Iw E (VMID_read ()) :=
  g_of_dqP dq_vmid
theorem g_asidP {Iw E : State → Prop} : G (ExecInvP W sX) (ExecInvP W sX) Iw E (ASID_read ()) :=
  g_of_dqP dq_asid

theorem el2Enabled_fst_eq_startP {u : State} (hI : ExecInvP W sX u) :
    (Regime.el2Enabled u).1 = SimdAccess.el2At sX.regs :=
  el2Enabled_fst_eq_start hI.1

/-- **Query bind** at `ExecInvP`. -/
theorem g_bind_el2EnabledP {Is' Iw E : State → Prop} {β : Type} {k : Bool → SailM β}
    (hk : ∀ v, SimdAccess.el2At sX.regs = v → G (ExecInvP W sX) Is' Iw E (k v)) :
    G (ExecInvP W sX) Is' Iw E (ArmFull.Functions.EL2Enabled () >>= k) := by
  unfold G; intro s hs
  have hrun := el2Enabled_run s
  show RunOK2 Is' Iw E (EStateM.bind (ArmFull.Functions.EL2Enabled ()) k s)
  simp only [EStateM.bind, hrun]
  refine hk _ (el2Enabled_fst_eq_startP hs).symm _ ?_
  exact sI_sameP s _ (el2Enabled_regs s) (el2Enabled_memG s) (el2Enabled_tagsG s) hs

theorem trapTarget_of_el2P (h : SimdAccess.el2At sX.regs = true) :
    ∀ u, ExecInvP W sX u → (2#2 : BitVec 2) = 1#2 ∨ ((2#2 : BitVec 2) = 2#2 ∧ (Regime.el2Enabled u).1 = true) :=
  fun _ hu => Or.inr ⟨rfl, (el2Enabled_fst_eq_startP hu).trans h⟩

/-- The system-access trap at any normal-result invariant (it always raises). -/
theorem g_systemAccessTrap_anyP {Is : State → Prop} (target : BitVec 2) (ec : Int) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hTarget : ∀ u, ExecInvP W sX u → target = 1#2 ∨ (target = 2#2 ∧ (Regime.el2Enabled u).1 = true)) :
    G (ExecInvP W sX) Is (fun v => projRegs v = projRegs sX) (TakenRegs sX) (AArch64_SystemAccessTrap target ec) :=
  fun u hu => sysTrapPC_takenRegs hu.1.1.1 (projRegs_of_execInvP hu) (hTarget u hu) hEc

/-- The leaf's EL0 `PSTATE` read at `ExecInvP`. -/
theorem g_readPSTATE_el0P {Is Iw E : State → Prop} {β : Type} {k : ProcState → SailM β}
    (h : ∀ v : ProcState, v.EL = EL0 → G (ExecInvP W sX) Is Iw E (k v)) :
    G (ExecInvP W sX) Is Iw E ((readReg Register.PSTATE : SailM ProcState) >>= k) := by
  intro s hs
  exact h _ (SysOpsW.el0_of_strong hs.1) s hs

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
