module

public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPerfOffDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPerfOffDefs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSpmOffDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSpmOffDefs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import IsaWitness.Std.Model.Agree
import all IsaWitness.Std.Model.Regime
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Arch.Exception.Internal.Run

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

/-- `HighestEL` is EL3, EL2 or EL1, never EL0: `IsHighestEL EL0` is `false` and reads nothing that changes. -/
theorem isHighestEL_el0_run (s : State) : IsHighestEL EL0 s = .ok false s := by
  have hH : ∀ el, HaveEL el = fun s => EStateM.Result.ok (haveEL s.regs el) s := fun el => funext (haveEL_run el)
  unfold IsHighestEL HighestEL
  simp only [hH, bind, EStateM.bind, pure, EStateM.pure]
  cases h3 : haveEL s.regs EL3 <;> cases h2 : haveEL s.regs EL2 <;> simp only [h3, h2, Bool.false_eq_true,
    ↓reduceIte] <;> simp only [EStateM.bind, EStateM.pure, h2, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- A highest-EL test of the EL0 start level takes its `false` arm (the `IsHighestEL`-gated sysreg writes are
UNDEFINED at EL0). -/
theorem g_isHighestEL0_bind {Pre Is Iw E : State → Prop} {β : Type} {k : Bool → SailM β}
    (hk : G Pre Is Iw E (k false)) : G Pre Is Iw E (IsHighestEL EL0 >>= k) := fun s hs => by
  show RunOK2 Is Iw E (EStateM.bind (IsHighestEL EL0) k s)
  simp only [EStateM.bind, isHighestEL_el0_run]
  exact hk s hs

/-- `if` split that hands each branch its condition, so later tests on the same values are decided. -/
theorem g_ite_h {Pre Is Iw E : State → Prop} {α : Type} (c : Prop) [Decidable c] {p q : SailM α}
    (hp : c → G Pre Is Iw E p) (hq : ¬ c → G Pre Is Iw E q) : G Pre Is Iw E (if c then p else q) := by
  by_cases h : c
  · rw [if_pos h]; exact hp h
  · rw [if_neg h]; exact hq h

/-- Feature bits are configuration: an `ExecInvW` state has the start state's. -/
theorem featureAt_of_execInvW {W : Footprint} {sX u : State} (hI : ExecInvW W sX u) (f : Feature) :
    featureAt u.regs f = featureAt sX.regs f := by
  have hA := hI.1.2
  have hF : sX.regs.FeatureImpl = u.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hA (.field .FeatureImpl) (by rw [Exception.Iesb.entryReadLocs_eq]; decide))
    simpa [Loc.copy] using this
  exact (featureAt_congr hF f).symm

/-- **Feature bind.** The continuation of `IsFeatureImplemented f` gets the start state's bit, the same term at
every read, so a later test of the same feature is decided by the branch fact of an earlier one. -/
theorem g_bind_feature {W : Footprint} {sX : State} {Is' Iw E : State → Prop} {β : Type} {f : Feature}
    {k : Bool → SailM β} (hk : G (ExecInvW W sX) Is' Iw E (k (featureAt sX.regs f))) :
    G (ExecInvW W sX) Is' Iw E (IsFeatureImplemented f >>= k) := fun s hs => by
  show RunOK2 Is' Iw E (EStateM.bind (IsFeatureImplemented f) k s)
  simp only [EStateM.bind, feature_run, featureAt_of_execInvW hs f]
  exact hk s hs

/-- Bridge from the signed start-state field (l6-2, `S3HypBase.pmuUserOff : PerfUserAccessOff s`): EL0 footprints
never contain `PMUSERENR_EL0`, so `ExecInvW`'s restore agreement keeps the start state's value. -/
theorem perfOffAt_of_start {W : Footprint} {sX : State} (hP : PerfUserAccessOff sX)
    (hW : ∀ l ∈ W, LocAlg.overlap (.bBitVec_64 .PMUSERENR_EL0) l = false) : PerfOffAt W sX := fun u hu => by
  have e : Loc.copy (.bBitVec_64 .PMUSERENR_EL0) u.regs sX.regs = sX.regs := by
    calc Loc.copy (.bBitVec_64 .PMUSERENR_EL0) u.regs sX.regs
        = Loc.copy (.bBitVec_64 .PMUSERENR_EL0) u.regs (Footprint.restore W sX.regs u.regs) := by rw [hu.2]
      _ = Footprint.restore W sX.regs (Loc.copy (.bBitVec_64 .PMUSERENR_EL0) u.regs u.regs) :=
          LocAlg.copy_restore_comm hW _ _ _
      _ = sX.regs := by rw [LocAlg.copy_self, hu.2]
  have w : u.regs.bank_BitVec_64 .PMUSERENR_EL0 = sX.regs.bank_BitVec_64 .PMUSERENR_EL0 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .PMUSERENR_EL0) e
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this
    exact this
  unfold PerfUserAccessOff at hP ⊢
  simp only [Register.PMUSERENR_EL0, Regs.ref_BitVec_64] at hP ⊢
  rw [w]; exact hP

/-- Bridge from the start-state field: `MDSCR_EL1` is outside EL0 footprints, so `ExecInvW` keeps its value. -/
theorem spmOffAt_of_start {W : Footprint} {sX : State} (hS : SpmUserAccessOff sX)
    (hW : ∀ l ∈ W, LocAlg.overlap (.bBitVec_64 .MDSCR_EL1) l = false) : SpmOffAt W sX := fun u hu => by
  have e : Loc.copy (.bBitVec_64 .MDSCR_EL1) u.regs sX.regs = sX.regs := by
    calc Loc.copy (.bBitVec_64 .MDSCR_EL1) u.regs sX.regs
        = Loc.copy (.bBitVec_64 .MDSCR_EL1) u.regs (Footprint.restore W sX.regs u.regs) := by rw [hu.2]
      _ = Footprint.restore W sX.regs (Loc.copy (.bBitVec_64 .MDSCR_EL1) u.regs u.regs) :=
          LocAlg.copy_restore_comm hW _ _ _
      _ = sX.regs := by rw [LocAlg.copy_self, hu.2]
  have w : u.regs.bank_BitVec_64 .MDSCR_EL1 = sX.regs.bank_BitVec_64 .MDSCR_EL1 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .MDSCR_EL1) e
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this
    exact this
  unfold SpmUserAccessOff at hS ⊢
  simp only [Register.MDSCR_EL1, Regs.ref_BitVec_64] at hS ⊢
  rw [w]; exact hS

/-- A read of `MDSCR_EL1` under `SpmOffAt` hands its continuation `EnSPM = 0`. -/
theorem g_readMDSCR_bind {W : Footprint} {sX : State} {Is' Iw E : State → Prop} {β : Type}
    {k : BitVec 64 → SailM β} (hS : SpmOffAt W sX)
    (hk : ∀ v, _get_MDSCR_EL1_Type_EnSPM v = 0#1 → G (ExecInvW W sX) Is' Iw E (k v)) :
    G (ExecInvW W sX) Is' Iw E ((readReg Register.MDSCR_EL1 : SailM (BitVec 64)) >>= k) := fun s hs =>
  hk _ (hS s hs) s hs

theorem pmuserenr_bits_of_off {v : BitVec 64} (h : v &&& 0x3D#64 = 0#64) :
    _get_PMUSERENR_EL0_Type_EN v = 0#1 ∧ _get_PMUSERENR_EL0_Type_CR v = 0#1 ∧ _get_PMUSERENR_EL0_Type_ER v = 0#1 ∧
      _get_PMUSERENR_EL0_Type_UEN v = 0#1 ∧ _get_PMUSERENR_EL0_Type_IR v = 0#1 := by
  have bit : ∀ i (hi : i < 64), (0x3D#64).getLsbD i = true → v[i] = false := fun i hi hc => by
    have := congrArg (fun x : BitVec 64 => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hc, Bool.and_true] at this
    rwa [BitVec.getLsbD_eq_getElem hi] at this
  have h0 := bit 0 (by omega) (by decide)
  have h2 := bit 2 (by omega) (by decide)
  have h3 := bit 3 (by omega) (by decide)
  have h4 := bit 4 (by omega) (by decide)
  have h5 := bit 5 (by omega) (by decide)
  unfold _get_PMUSERENR_EL0_Type_EN _get_PMUSERENR_EL0_Type_CR _get_PMUSERENR_EL0_Type_ER
    _get_PMUSERENR_EL0_Type_UEN _get_PMUSERENR_EL0_Type_IR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
                                   subst this; simp [Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, h0, h2, h3, h4, h5])

/-- A read of `PMUSERENR_EL0` under `PerfOffAt` hands its continuation the five user-access bits as `0`. -/
theorem g_readPMUSERENR_bind {W : Footprint} {sX : State} {Is' Iw E : State → Prop} {β : Type}
    {k : BitVec 64 → SailM β} (hP : PerfOffAt W sX)
    (hk : ∀ v, _get_PMUSERENR_EL0_Type_EN v = 0#1 → _get_PMUSERENR_EL0_Type_CR v = 0#1 →
      _get_PMUSERENR_EL0_Type_ER v = 0#1 → _get_PMUSERENR_EL0_Type_UEN v = 0#1 →
      _get_PMUSERENR_EL0_Type_IR v = 0#1 → G (ExecInvW W sX) Is' Iw E (k v)) :
    G (ExecInvW W sX) Is' Iw E ((readReg Register.PMUSERENR_EL0 : SailM (BitVec 64)) >>= k) := fun s hs => by
  obtain ⟨h0, h2, h3, h4, h5⟩ := pmuserenr_bits_of_off (hP s hs)
  exact hk _ h0 h2 h3 h4 h5 s hs

/-- With the debug state off, the model is not halted (same argument as `S3Slice.halted_of_off`). -/
theorem halted_false_of_off {s : State} (hoff : Debug.Off s) : Halted () s = .ok false s := by
  obtain ⟨w, hw, _, _, hst⟩ := hoff.noHalt.edscr
  have hrun := Exception.halted_run s
  obtain ⟨u, hred, _⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  have hweq : w = Exception.edscrB s.regs :=
    (EStateM.Result.ok.inj (hred.symm.trans (Exception.edscr_read_run s))).1
  subst hweq
  have hhb : Exception.haltedB s.regs = false := by
    unfold Exception.haltedB
    rcases hst with h1 | h1 <;> simp [h1]
  rwa [hhb] at hrun

theorem off_of_execInvW {W : Footprint} {sX s : State} (h : ExecInvW W sX s) : Debug.Off s := by
  have h1 := (execW_iff.mp (execW_of_execInv h.1)).1
  unfold CycleExecReady at h1
  exact h1.1.off

/-- A `Halted()` test on an execution state is `false` (debug state off, `ExecW`). -/
theorem g_halted_bind {W : Footprint} {sX : State} {Is' Iw E : State → Prop} {β : Type} {k : Bool → SailM β}
    (hk : G (ExecInvW W sX) Is' Iw E (k false)) : G (ExecInvW W sX) Is' Iw E (Halted () >>= k) := fun s hs => by
  show RunOK2 Is' Iw E (EStateM.bind (Halted ()) k s)
  simp only [EStateM.bind, halted_false_of_off (off_of_execInvW hs)]
  exact hk s hs

theorem ps_halted {W : Footprint} {sX : State} : Ps W sX (Halted ()) := fun s hs => by
  show RunOK2 _ _ _ (Halted () s)
  rw [halted_false_of_off (off_of_execInvW hs)]
  exact hs

theorem ps_edscrRead {W : Footprint} {sX : State} : Ps W sX (EDSCR_read ()) := fun s hs => by
  show RunOK2 _ _ _ (EDSCR_read () s)
  rw [Exception.edscr_read_run]
  exact hs

/-- `EL2Enabled()` reads configuration only. -/
theorem ps_el2Enabled {W : Footprint} {sX : State} : Ps W sX (ArmFull.Functions.EL2Enabled ()) := fun s hs => by
  show RunOK2 _ _ _ (ArmFull.Functions.EL2Enabled () s)
  rw [el2Enabled_run s]
  exact sI_same s _ (el2Enabled_regs s) (el2Enabled_memG s) (el2Enabled_tagsG s) hs

/-- A sysreg trap to EL3, closed from the gap. -/
theorem ps_el3SysTrap {W : Footprint} {sX : State} (hT : EL3SysTrapsAt W sX) (ec : Int)
    (hec : ec = 24 ∨ ec = 25 ∨ ec = 29) : Ps W sX (AArch64_SystemAccessTrap 3#2 ec) :=
  fun u hu => hT u (.systemAccessTrap 3#2 ec) hu ⟨rfl, hec⟩

end

end IsaWitness.Std.Cycle.Proof.SysGen
