/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Run
import IsaWitness.Std.Base.Regs.GPR
import IsaWitness.Std.Kit.LoadStore.RegOffset

public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB

/-! # DISPRES W6: `DBGDTRTX_EL0` write dispatch root

`RootOK` (`SysGen`) for `DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254`, a member of the open-roots list: proved for every
encoding argument and every `0 ≤ t ≤ 31`, under the sysreg EL3 trap gap `EL3SysTrapsAt` (the `t3` field of
`SysRegCtx`). `Halted` is a register query. Its halted branch writes `Xt` to `DBGDTRTX_EL0`, a census data
location, so the write is terminal. Otherwise each strong state is at EL0, and the EL0 branch is a cascade of guards:
an EL1 / EL2 / EL3 access trap (EL2 only when its guard implies `EL2Enabled`, EL3 by the gap) or the same terminal
write. The tree rules are those of the timer roots (`S3SysTimerCntpTvalWr`) plus the EL3 trap. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof.TimerRootsDT
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open IsaWitness.Std.Cycle.Proof

public section

/-! ## Register-conditioned terminal predicate and register queries -/

/-- `Pt` from the strong states whose registers satisfy `P`. -/
private def PtR (W : Footprint) (sX : IsaWitness.Std.State) (P : Regs → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → P s.regs → RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (m s)

/-- A register query: returns `f regs` and keeps registers, memory and tags. -/
private def RQ (W : Footprint) (sX : IsaWitness.Std.State) {α : Type} (f : Regs → α) (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ t, m s = .ok (f s.regs) t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

variable {W : Footprint} {sX : IsaWitness.Std.State}

private theorem rq_pure {α : Type} (x : α) : RQ W sX (fun _ => x) (pure x : SailM α) :=
  fun s _ => ⟨s, rfl, rfl, rfl, rfl⟩

private theorem rq_readReg {α : Type} (R : RegisterRef Regs α) : RQ W sX (fun r => R.get r) (readReg R : SailM α) :=
  fun s _ => ⟨s, PreSail.readReg_apply R s, rfl, rfl, rfl⟩

private theorem rq_el2 : RQ W sX (fun r => SimdAccess.el2At r) (EL2Enabled ()) := fun s hs => by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  have ⟨hr, hm, ht, _⟩ := bumpsState_same (SimdAccess.el2Sites s.regs) s
  exact ⟨_, by rw [Regime.el2Enabled_run s, SimdAccess.el2EnabledSites s hU.noAArch32Above hU.aa64el0], hr, hm, ht⟩

private theorem rq_feat (f : Feature) : RQ W sX (fun r => featureAt r f) (IsFeatureImplemented f) :=
  fun s _ => ⟨s, Exception.isFeatureImplemented_run f s, rfl, rfl, rfl⟩

private theorem rq_haveEL (el : BitVec 2) : RQ W sX (fun r => Regime.haveEL r el) (HaveEL el) :=
  fun s _ => ⟨s, Regime.haveEL_run el s, rfl, rfl, rfl⟩

private theorem rq_bind {α β : Type} {f : Regs → α} {g : α → Regs → β} {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, RQ W sX (g v) (k v)) : RQ W sX (fun r => g (f r) r) (m >>= k) := fun s hs => by
  obtain ⟨t, hrun, hr, hmm, ht⟩ := hm s hs
  obtain ⟨t2, hrun2, hr2, hm2, ht2⟩ := hk (f s.regs) t (execInvW_same hr hmm ht hs)
  refine ⟨t2, ?_, hr2.trans hr, hm2.trans hmm, ht2.trans ht⟩
  rw [IsaWitness.Std.Regime.bind_okS hrun, hrun2, hr]

private theorem rq_ite {α : Type} (c : Bool) {f1 f2 : Regs → α} {a b : SailM α}
    (h1 : RQ W sX f1 a) (h2 : RQ W sX f2 b) :
    RQ W sX (fun r => if c then f1 r else f2 r) (if c then a else b) := by
  cases c
  · exact h2
  · exact h1

private theorem ptR_bind {α β : Type} {P : Regs → Prop} {f : Regs → α} {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, PtR W sX (fun r => P r ∧ f r = v) (k v)) : PtR W sX P (m >>= k) :=
  fun s hs hP => by
    obtain ⟨t, hrun, hr, hmm, ht⟩ := hm s hs
    rw [IsaWitness.Std.Regime.bind_okS hrun]
    exact hk (f s.regs) t (execInvW_same hr hmm ht hs) ⟨hr ▸ hP, by rw [hr]⟩

private theorem ptR_ite {α : Type} {P : Regs → Prop} (c : Bool) {a b : SailM α}
    (h1 : c = true → PtR W sX P a) (h2 : c = false → PtR W sX P b) : PtR W sX P (if c then a else b) := by
  cases c
  · exact h2 rfl
  · exact h1 rfl

private theorem runOK2_isW {α : Type} {r : EStateM.Result (Sail.Error exception) IsaWitness.Std.State α}
    (h : RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) r) : RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) r := by
  cases r with
  | ok a t => exact (h : ExecInvW W sX t).1.1
  | error e t => cases e <;> exact h

private theorem ptR_trap1 (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) {P : Regs → Prop} :
    PtR W sX P (AArch64_SystemAccessTrap EL1 (BitVec.toNat 0x18#8)) := fun s hs _ =>
  runOK2_isW (systemAccessTrap_runOK2 hW ha64 hs EL1 _ (Or.inr (Or.inr rfl)) (Or.inl rfl))

private theorem ptR_trap2 (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) {P : Regs → Prop}
    (hP : ∀ r, P r → SimdAccess.el2At r = true) :
    PtR W sX P (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8)) := fun s hs hPs => by
  have hU := ((cycleExecReady_iff s).1 hs.1.1.1).1.user
  have hel2 : (Regime.el2Enabled s).1 = true := by
    rw [SimdAccess.el2EnabledSites _ hU.noAArch32Above hU.aa64el0]; exact hP _ hPs
  exact runOK2_isW (systemAccessTrap_runOK2 hW ha64 hs EL2 _ (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, hel2⟩))

private theorem ptR_xset {P : Regs → Prop} (t : BitVec 5) (v : BitVec 64) : PtR W sX P (X_set t.toNat 64 v) :=
  fun s hs _ => pt_iff.1 (pt_x_set64 W sX t v) s hs

private theorem ptR_absurd {α : Type} {P : Regs → Prop} {m : SailM α}
    (h : ∀ s, ExecInvW W sX s → P s.regs → False) : PtR W sX P m :=
  fun s hs hP => (h s hs hP).elim

private theorem el0_of_execInvW {s : IsaWitness.Std.State} (hs : ExecInvW W sX s) : s.regs.PSTATE.EL = EL0 :=
  ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0

private theorem pt_of_ptR {α : Type} {m : SailM α} (h : PtR W sX (fun _ => True) m) : Pt W sX m :=
  pt_iff.2 fun s hs => h s hs trivial

/-- One step of a register-query / branch tree. -/
macro "rq_solve" : tactic => `(tactic| repeat' (first
  | exact rq_pure _ | exact rq_readReg _ | exact rq_el2 | exact rq_feat _ | exact rq_haveEL _
  | apply rq_bind | apply rq_ite | intro _))

/-- Drive a `PtR` goal through queries and branches down to its leaves. -/
macro "ptr_solve" hW:term:max ha64:term:max : tactic => `(tactic| repeat' (first
  | exact ptR_xset _ _
  | exact ptR_trap1 $hW $ha64
  | (apply ptR_trap2 $hW $ha64; intro r hP; simp_all; done)
  | (apply ptR_absurd; intro s hs hP; have := el0_of_execInvW hs; simp_all [Register.PSTATE]; done)
  | (apply ptR_bind; case hm => rq_solve)
  | apply ptR_ite
  | intro _))



/-! ## Lean tree rules: forget query values unless a guard needs them -/

/-- A query whose value the rest does not need for the invariant. -/
private theorem ptR_bindF {α β : Type} {P : Regs → Prop} {f : Regs → α} {m : SailM α} {k : α → SailM β}
    (hm : RQ W sX f m) (hk : ∀ v, PtR W sX P (k v)) : PtR W sX P (m >>= k) :=
  ptR_bind hm fun v s hs hP => hk v s hs hP.1

/-- A guard query followed by an EL2 access trap when it holds: the guard implies `EL2Enabled`. -/
private theorem ptR_condTrap2 (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) {P : Regs → Prop}
    {f : Regs → Bool} {m : SailM Bool} {rest : SailM Unit}
    (hm : RQ W sX f m) (hg : ∀ r, f r = true → SimdAccess.el2At r = true) (hr : PtR W sX P rest) :
    PtR W sX P (m >>= fun w => if w then AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8) else rest) :=
  ptR_bind hm fun v => ptR_ite v
    (fun hv => ptR_trap2 hW ha64 fun r hr2 => hg r (hr2.2.trans hv))
    (fun _ s hs hP => hr s hs hP.1)

/-- An `UNKNOWN` draw keeps registers, memory and tags. -/
private theorem ptR_unknown {β : Type} {P : Regs → Prop} (n : Nat) {k : BitVec n → SailM β}
    (hk : ∀ v, PtR W sX P (k v)) : PtR W sX P (__UNKNOWN_bits n >>= k) := fun s hs hP => by
  obtain ⟨a, t, hrun, hr, hm, ht⟩ : ∃ a t, __UNKNOWN_bits n s = .ok a t ∧ t.regs = s.regs ∧
      t.mem = s.mem ∧ t.tags = s.tags := ⟨_, _, rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Regime.bind_okS hrun]
  exact hk a t (execInvW_same hr hm ht hs) (hr ▸ hP)

/-- `X_read t 64` is a register query. -/
private theorem rq_xread (b : BitVec 5) :
    RQ W sX (fun r => IsaWitness.Std.Forms.AddSubShift.rd64 b r) (X_read ((b.toNat : Nat) : Int) 64) :=
  fun s _ => ⟨s, IsaWitness.Std.LdstKit.xm_read b s, rfl, rfl, rfl⟩

/-- A write of `CNTP_CVAL_EL0` (a census data location) is a terminal write. -/
private theorem ptR_wr_CNTP_CVAL_EL0 {P : Regs → Prop} (x : BitVec 64) :
    PtR W sX P (writeReg Register.CNTP_CVAL_EL0 x : SailM PUnit) := fun s hs _ =>
  pt_iff.1 (pt_writeReg _ x [.bBitVec_64 .CNTP_CVAL_EL0]
    (frames_of_copy _ x _ (List.pairwise_singleton _ _) (fun _ => rfl))
    (by rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel)) s hs

/-- A write of `CNTHP_CVAL_EL2` (a census data location) is a terminal write. -/
private theorem ptR_wr_CNTHP_CVAL_EL2 {P : Regs → Prop} (x : BitVec 64) :
    PtR W sX P (writeReg Register.CNTHP_CVAL_EL2 x : SailM PUnit) := fun s hs _ =>
  pt_iff.1 (pt_writeReg _ x [.bBitVec_64 .CNTHP_CVAL_EL2]
    (frames_of_copy _ x _ (List.pairwise_singleton _ _) (fun _ => rfl))
    (by rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel)) s hs

/-- A write of `CNTHPS_CVAL_EL2` (a census data location) is a terminal write. -/
private theorem ptR_wr_CNTHPS_CVAL_EL2 {P : Regs → Prop} (x : BitVec 64) :
    PtR W sX P (writeReg Register.CNTHPS_CVAL_EL2 x : SailM PUnit) := fun s hs _ =>
  pt_iff.1 (pt_writeReg _ x [.bBitVec_64 .CNTHPS_CVAL_EL2]
    (frames_of_copy _ x _ (List.pairwise_singleton _ _) (fun _ => rfl))
    (by rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel)) s hs

/-- A write of `CNTHV_CVAL_EL2` (a census data location) is a terminal write. -/
private theorem ptR_wr_CNTHV_CVAL_EL2 {P : Regs → Prop} (x : BitVec 64) :
    PtR W sX P (writeReg Register.CNTHV_CVAL_EL2 x : SailM PUnit) := fun s hs _ =>
  pt_iff.1 (pt_writeReg _ x [.bBitVec_64 .CNTHV_CVAL_EL2]
    (frames_of_copy _ x _ (List.pairwise_singleton _ _) (fun _ => rfl))
    (by rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel)) s hs

/-- A write of `CNTHVS_CVAL_EL2` (a census data location) is a terminal write. -/
private theorem ptR_wr_CNTHVS_CVAL_EL2 {P : Regs → Prop} (x : BitVec 64) :
    PtR W sX P (writeReg Register.CNTHVS_CVAL_EL2 x : SailM PUnit) := fun s hs _ =>
  pt_iff.1 (pt_writeReg _ x [.bBitVec_64 .CNTHVS_CVAL_EL2]
    (frames_of_copy _ x _ (List.pairwise_singleton _ _) (fun _ => rfl))
    (by rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel)) s hs

/-- A write of `CNTV_CVAL_EL0` (a census data location) is a terminal write. -/
private theorem ptR_wr_CNTV_CVAL_EL0 {P : Regs → Prop} (x : BitVec 64) :
    PtR W sX P (writeReg Register.CNTV_CVAL_EL0 x : SailM PUnit) := fun s hs _ =>
  pt_iff.1 (pt_writeReg _ x [.bBitVec_64 .CNTV_CVAL_EL0]
    (frames_of_copy _ x _ (List.pairwise_singleton _ _) (fun _ => rfl))
    (by rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel)) s hs

/-- A write of `DBGDTRTX_EL0` (a census data location) is a terminal write. -/
private theorem ptR_wr_DBGDTRTX_EL0 {P : Regs → Prop} (x : BitVec 64) :
    PtR W sX P (writeReg Register.DBGDTRTX_EL0 x : SailM PUnit) := fun s hs _ =>
  pt_iff.1 (pt_writeReg _ x [.bBitVec_64 .DBGDTRTX_EL0]
    (frames_of_copy _ x _ (List.pairwise_singleton _ _) (fun _ => rfl))
    (by rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel)) s hs

/-- An EL3 access trap, from the sysreg EL3 trap gap. -/
private theorem ptR_trap3 (hT : SysGen.EL3SysTrapsAt W sX) {P : Regs → Prop} :
    PtR W sX P (AArch64_SystemAccessTrap EL3 (BitVec.toNat 0x18#8)) := fun s hs _ =>
  runOK2_isW (SysGen.ps_el3SysTrap hT _ (Or.inl (by decide)) s hs)

macro "rq2" : tactic => `(tactic| repeat' (first
  | with_reducible exact rq_pure _ | with_reducible exact rq_readReg _ | with_reducible exact rq_el2
  | with_reducible exact rq_feat _ | with_reducible exact rq_haveEL _ | with_reducible exact rq_xread _
  | with_reducible apply rq_bind | with_reducible apply rq_ite | (unfold PhysicalCountInt) | (unfold Halted) | (unfold EDSCR_read) | intro _))

macro "ptr2" hW:term:max ha64:term:max hT:term:max : tactic => `(tactic| repeat' (first
  | with_reducible exact ptR_xset _ _
  | with_reducible exact ptR_trap1 $hW $ha64
  | with_reducible exact ptR_trap3 $hT
  | with_reducible exact ptR_wr_CNTP_CVAL_EL0 _
  | with_reducible exact ptR_wr_CNTHP_CVAL_EL2 _
  | with_reducible exact ptR_wr_CNTHPS_CVAL_EL2 _
  | with_reducible exact ptR_wr_CNTHV_CVAL_EL2 _
  | with_reducible exact ptR_wr_CNTHVS_CVAL_EL2 _
  | with_reducible exact ptR_wr_CNTV_CVAL_EL0 _
  | with_reducible exact ptR_wr_DBGDTRTX_EL0 _
  | (with_reducible apply ptR_condTrap2 $hW $ha64
     case hm => rq2
     case hg => intro r h; cases hE : SimdAccess.el2At r <;> simp_all)
  | (with_reducible apply ptR_unknown)
  | (with_reducible apply ptR_bindF; case hm => rq2)
  | with_reducible apply ptR_ite
  | (intro (_ : Bool))
  | (intro (_ : _ = Bool.true)) | (intro (_ : _ = Bool.false)) | intro (_ : BitVec _)))

/-- A transfer register `0 ≤ t ≤ 31` is the value of a 5-bit register number. -/
private theorem int_reg5 (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) : ∃ b : BitVec 5, ((b.toNat : Nat) : Int) = t :=
  ⟨BitVec.ofNat 5 t.toNat, by simp only [BitVec.toNat_ofNat]; omega⟩

set_option maxHeartbeats 1000000 in
theorem dbgdtrtxWrite_rootOK {W : Footprint} {sX : IsaWitness.Std.State} (hW : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hT : SysGen.EL3SysTrapsAt W sX) :
    SysGen.RootOK W sX DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 := by
  intro el op0 op1 CRn op2 CRm t ht s hs
  obtain ⟨b, rfl⟩ := int_reg5 t ht
  have h : PtR W sX (fun _ => True) (DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 el op0 op1 CRn op2 CRm b.toNat) := by
    unfold DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254
    dsimp only
    apply ptR_bind (rq_readReg _); intro v0
    repeat (apply ptR_bindF (rq_readReg _); intro _)
    apply ptR_bindF
    case hm => rq2
    intro _
    apply ptR_ite
    · intro _
      ptr2 hW ha64 hT
    · intro _
      apply ptR_ite
      · intro _
        ptr2 hW ha64 hT
      · intro hc; apply ptR_absurd; intro s hs hP; have := el0_of_execInvW hs; simp_all [Register.PSTATE]
  exact h s hs trivial

end

end IsaWitness.Std.Cycle.Proof.TimerRootsDT
