/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import IsaWitness.Std.Cycle.Proof.S3GcsUnreachable
import IsaWitness.Std.Base.Regs.GPR

/-!
# S3 Gap 12 (`UserSysOp.keyed` reduction & `UserSysOp.hint` non-wait obligations)

1. `sysRow_run_eq_userSysReg`: reduces every `UserSysOp.keyed row t` directly to
   `UserSysReg.access r t (row.dir == .read)` via `row.el0`, so `UserSysOp.keyed` requires no
   separate obligation beyond `UserSysOp.read` / `UserSysOp.write`.
2. `hint_csdb_ps` / `hint_nop_ps` / `hint_yield_ps` / `hint_sev_ps` / `hint_dgh_ps` /
   `hint_psb_ps` / `hint_tsb_ps` / `hint_gcsb_ps` / `hint_clrbhb_ps`: pure no-op hints
   preserve `ExecInvW W sX` (`Ps`).
3. `hint_sevl_pt` / `hint_bti_pt` / `hint_chkfeat_pt`: `SEVL` writes only `Register.EventRegister`,
   `BTI` writes only `Register.BTypeNext`, and `CHKFEAT` writes only `X16` (with `HaveGCS () = false`
   under `ExecFrame`), so all three satisfy `Pt W sX` (terminal call preserving `ExecW sX`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## `UserSysOp.keyed` reduces directly to `UserSysOp.read` / `UserSysOp.write` -/

/-- Every `SysRow` call (`UserSysOp.keyed row t`) is definitionally equal to a `UserSysOp.read`
or `UserSysOp.write` of the certified `UserSysReg` witnessed by `row.el0`. -/
theorem sysRow_run_eq_userSysReg (row : SysRow) (t : BitVec 5) :
    ∃ r : UserSysReg,
      (Call.userSys (.keyed row t)).run =
        if row.dir = .read then (Call.userSys (.read r t)).run
        else (Call.userSys (.write r t)).run := by
  obtain ⟨r, hkey, _⟩ := row.el0
  refine ⟨r, ?_⟩
  have hop0 : row.op0 = r.op0 := by simp only [SysRow.op0, UserSysReg.op0, hkey]
  have hop1 : row.op1 = r.op1 := by simp only [SysRow.op1, UserSysReg.op1, hkey]
  have hcrn : row.crn = r.crn := by simp only [SysRow.crn, UserSysReg.crn, hkey]
  have hcrm : row.crm = r.crm := by simp only [SysRow.crm, UserSysReg.crm, hkey]
  have hop2 : row.op2 = r.op2 := by simp only [SysRow.op2, UserSysReg.op2, hkey]
  cases hdir : row.dir <;>
    simp only [Call.run, UserSysOp.run, SysRow.run, UserSysReg.access, hdir,
      hop0, hop1, hcrn, hcrm, hop2, ↓reduceIte, reduceCtorEq, decide_true, decide_false]

/-! ## Non-wait `UserSysOp.hint` obligations -/

/-- `CSDB` is a pure no-op preserving `ExecInvW W sX`. -/
theorem hint_csdb_ps (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (Call.userSys (.hint .SystemHintOp_CSDB)).run :=
  ps_iff.2 fun u hI => execInvW_same (s := u) rfl rfl rfl hI

/-- `NOP` is a pure no-op preserving `ExecInvW W sX`. -/
theorem hint_nop_ps (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (Call.userSys (.hint .SystemHintOp_NOP)).run :=
  ps_iff.2 fun u hI => execInvW_same (s := u) rfl rfl rfl hI

/-- `YIELD` is a pure no-op preserving `ExecInvW W sX`. -/
theorem hint_yield_ps (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (Call.userSys (.hint .SystemHintOp_YIELD)).run :=
  ps_iff.2 fun u hI => execInvW_same (s := u) rfl rfl rfl hI

/-- `SEV` is a pure no-op preserving `ExecInvW W sX`. -/
theorem hint_sev_ps (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (Call.userSys (.hint .SystemHintOp_SEV)).run :=
  ps_iff.2 fun u hI => execInvW_same (s := u) rfl rfl rfl hI

/-- `DGH` is a pure no-op preserving `ExecInvW W sX`. -/
theorem hint_dgh_ps (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (Call.userSys (.hint .SystemHintOp_DGH)).run :=
  ps_iff.2 fun u hI => execInvW_same (s := u) rfl rfl rfl hI

/-- `PSB` is a pure no-op preserving `ExecInvW W sX`. -/
theorem hint_psb_ps (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (Call.userSys (.hint .SystemHintOp_PSB)).run :=
  ps_iff.2 fun u hI => execInvW_same (s := u) rfl rfl rfl hI

/-- `TSB` is a pure no-op preserving `ExecInvW W sX`. -/
theorem hint_tsb_ps (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (Call.userSys (.hint .SystemHintOp_TSB)).run :=
  ps_iff.2 fun u hI => execInvW_same (s := u) rfl rfl rfl hI

/-- `GCSB` is a pure no-op preserving `ExecInvW W sX`. -/
theorem hint_gcsb_ps (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (Call.userSys (.hint .SystemHintOp_GCSB)).run :=
  ps_iff.2 fun u hI => execInvW_same (s := u) rfl rfl rfl hI

/-- `CLRBHB` is a pure no-op preserving `ExecInvW W sX`. -/
theorem hint_clrbhb_ps (W : Footprint) (sX : IsaWitness.Std.State) :
    Ps W sX (Call.userSys (.hint .SystemHintOp_CLRBHB)).run :=
  ps_iff.2 fun u hI => execInvW_same (s := u) rfl rfl rfl hI

/-! ## Single-register write helper for `SEVL` and `BTI` (`Pt`) -/

private theorem pt_of_reg_write (l : Loc) (f : Regs → Regs)
    (hFrames : Footprint.Frames [l] f)
    (hReady : ∀ k ∈ readyLocs, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false)
    (hExec : ∀ k ∈ execFrameLocs, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false)
    (hKmc : ∀ k ∈ kmcLocs, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false)
    (hTrans : ∀ k ∈ ArchFacts.translationControlLocs, ∀ m ∈ ([l] : Footprint),
      UserView.LocAlg.overlap k m = false)
    (hIt : ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap (.field .ShouldAdvanceIT) m = false)
    (W : Footprint) (sX : IsaWitness.Std.State) (prog : SailM Unit)
    (hRun : ∀ u, ExecInvW W sX u → prog u = .ok () { u with regs := f u.regs }) :
    Pt W sX prog := by
  refine pt_iff.2 fun u hI => ?_
  rw [hRun u hI]
  change ExecW sX { u with regs := f u.regs }
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI.1.1
  have dis : ∀ {ls : List Loc},
      (∀ k ∈ ls, ∀ m ∈ ([l] : Footprint), UserView.LocAlg.overlap k m = false) →
      Agree ls u.regs (f u.regs) :=
    fun hd k hk => UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged hFrames (hd k hk) u.regs)
  refine ⟨cycleExecReady_frames_disjoint _ _ hFrames u hReady h1,
    execFrame_frames_disjoint _ _ hFrames hExec u.regs h2,
    kmc_of_agree (dis hKmc) h3, ?_, ?_, Cycle.takenInv_congr (e := u) rfl rfl h6⟩
  · have a := dis (ls := [.field .ShouldAdvanceIT]) (by simpa using hIt)
    have h := congrArg (fun q : Regs => q.ShouldAdvanceIT) (a _ (List.mem_singleton_self _))
    simp only [Loc.copy] at h
    rw [show Register.ShouldAdvanceIT.get (f u.regs) =
      Register.ShouldAdvanceIT.get u.regs from h.symm]
    exact h4
  · intro va
    rw [← h5 va]
    exact ArchFacts.cfgAtControlLocal u _ va (dis hTrans)

private theorem eventReg_frames :
    Footprint.Frames [.bBitVec_1 .EventRegister] (Register.EventRegister.set 1#1) := by
  intro r
  cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.EventRegister, Regs.ref_BitVec_1]
  congr 1
  funext k
  by_cases hk : k = .EventRegister
  · subst hk; simp only [RegMap.set, ↓reduceIte]
  · simp only [RegMap.set, hk, ↓reduceIte]

private theorem btypeNext_frames :
    Footprint.Frames [.field .BTypeNext] (Register.BTypeNext.set 0#2) := by
  intro r
  cases r
  rfl

/-- `SEVL` sets `EventRegister := 1#1` and preserves `ExecW sX` (terminal call `Pt`). -/
theorem hint_sevl_pt (W : Footprint) (sX : IsaWitness.Std.State) :
    Pt W sX (Call.userSys (.hint .SystemHintOp_SEVL)).run :=
  pt_of_reg_write (.bBitVec_1 .EventRegister) (Register.EventRegister.set 1#1) eventReg_frames
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    W sX _ (fun _ _ => rfl)

/-- `BTI` sets `BTypeNext := 0#2` and preserves `ExecW sX` (terminal call `Pt`). -/
theorem hint_bti_pt (W : Footprint) (sX : IsaWitness.Std.State) :
    Pt W sX (Call.userSys (.hint .SystemHintOp_BTI)).run :=
  pt_of_reg_write (.field .BTypeNext) (Register.BTypeNext.set 0#2) btypeNext_frames
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    W sX _ (fun _ _ => rfl)

private def chkfeatMask : BitVec 64 :=
  Complement.complement (BitVec.update (Zeros (n := 64)) 0 (Bit 0#1))

private theorem r16_chkfeat_frames :
    Footprint.Frames [.gpr ⟨16, by omega⟩]
      (fun r => { r with gpr := r.gpr.set 16 (r.gpr[16] &&& chkfeatMask) }) := by
  intro r
  cases r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]
  congr 1
  apply Vector.ext
  intro i hi
  by_cases h : i = 16
  · subst h; simp; rfl
  · simp [Vector.getElem_set_ne, Ne.symm h]

/-- `CHKFEAT` reads `X16`, queries `HaveGCS ()` (false under `ExecFrame`), and writes `X16`,
preserving `ExecW sX` (terminal call `Pt`). -/
theorem hint_chkfeat_pt (W : Footprint) (sX : IsaWitness.Std.State) :
    Pt W sX (Call.userSys (.hint .SystemHintOp_CHKFEAT)).run := by
  refine pt_of_reg_write (.gpr ⟨16, by omega⟩)
    (fun r => { r with gpr := r.gpr.set 16 (r.gpr[16] &&& chkfeatMask) }) r16_chkfeat_frames
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    W sX _ (fun u hI => ?_)
  have hNoGcs : featureAt u.regs .FEAT_GCS = false := noGcs_of_execFrame hI.1.1.2.1
  have hHaveGcs : HaveGCS () u = .ok false u := by
    unfold HaveGCS IsFeatureImplemented
    simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
    change EStateM.Result.ok (featureAt u.regs .FEAT_GCS) u = EStateM.Result.ok false u
    rw [hNoGcs]
  have hRead : X_read 16 64 u = .ok u.regs.gpr[16] u :=
    IsaWitness.Std.Regs.x_read64_spec 16 u (by omega)
  have hWrite : ∀ v, X_set 16 64 v u = .ok () { u with regs := { u.regs with gpr := u.regs.gpr.set 16 v } } :=
    fun v => IsaWitness.Std.Regs.x_write64_spec 16 v u (by omega)
  change (do
    let w__8 ← X_read 16 64
    let w__9 ← AArch64_ChkFeat w__8
    X_set 16 64 w__9) u = _
  simp only [bind, EStateM.bind, hRead]
  unfold AArch64_ChkFeat
  simp only [bind, EStateM.bind, pure, EStateM.pure, hHaveGcs, Bool.false_eq_true, ↓reduceIte, chkfeatMask]
  exact hWrite _

/-! ## Non-vacuous witness -/

/-- Non-vacuous witness exercising `hint_csdb_ps` and `hint_sevl_pt` on `execInv_pilot`. -/
theorem s3_userSysHint_sat :
    ∃ sX : IsaWitness.Std.State,
      RunOK2 (ExecInvW [.bInt .SEE] sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX)
        ((Call.userSys (.hint .SystemHintOp_CSDB)).run sX) ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone [.bInt .SEE] sX)
        ((Call.userSys (.hint .SystemHintOp_SEVL)).run sX) := by
  obtain ⟨sX, hExec⟩ := execInv_pilot
  have hStart : ExecInvW [.bInt .SEE] sX sX := ⟨hExec, Exception.restore_self [.bInt .SEE] sX.regs⟩
  exact ⟨sX, ps_iff.1 (hint_csdb_ps _ sX) sX hStart, pt_iff.1 (hint_sevl_pt _ sX) sX hStart⟩


end

end IsaWitness.Std.Cycle.Proof
