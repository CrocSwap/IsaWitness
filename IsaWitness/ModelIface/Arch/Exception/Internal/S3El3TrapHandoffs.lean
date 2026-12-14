/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Exception.Internal.S3EntryLivenessSveSme
public import IsaWitness.ModelIface.Arch.Exception.Internal.S3TakeExceptionEdscr
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.EntryCtx
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.HaltedOff
public import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Transport
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Exception.Drive (Same)
open IsaWitness.Std.Translate.Proof

namespace IsaWitness.ModelIface.Arch.S3El3Traps
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem catchQuiet_of_off (s before : State) (hOff : Debug.Off s) (same : Same s before) :
    CatchQuiet before := by
  obtain ⟨u, hrun, _, _, _, _⟩ := hOff.noHalt.edeccr before same
  have hEq : EDECCR_read () before =
      .ok (BitVec.slice (Register.OSECCR_EL1.get before.regs) 0 32) before := by
    simp only [EDECCR_read, readReg, PreSail.readReg, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, bind, EStateM.bind, EStateM.Result.ok.injEq, and_true]
    ext i hi
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  rw [hEq] at hrun
  exact (EStateM.Result.ok.inj hrun).1

private theorem condSyndrome_ok (s : State)
    (a64 : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ v t, ConditionSyndrome () s = .ok v t ∧ Same s t := by
  let c := bumpState 725 s
  let final := bumpState 726 c
  obtain ⟨cv, cond⟩ : ∃ v, undefined_bitvector_at (nextLabel 725 s) 4 c = .ok v c := ⟨_, rfl⟩
  obtain ⟨sv, synd⟩ : ∃ v, undefined_bitvector_at (nextLabel 726 c) 5 final = .ok v final := ⟨_,
    rfl⟩
  let value := Sail.BitVec.updateSubrange (BitVec.update sv 4 (Bit 1#1)) 3 0 0b1110#4
  have state64 := usingAArch32_run final (show final.regs.PSTATE.nRW = 0#1 from a64)
    (show featureAt final.regs .FEAT_AA64EL0 = true from aa64)
  refine ⟨value, final, ?_, rfl, rfl, rfl, rfl⟩
  simp only [ConditionSyndrome, Bind.bind, EStateM.bind, occLabel_run, cond, synd, state64,
    Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, value, c, final]

theorem fpAccessTrap3_handoff (s : State)
    (a64 : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ (rec : ExceptionRecord) (before : State),
      Same s before ∧ rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ rec.pavalid = false ∧
      AArch64_AdvSIMDFPAccessTrap 3#2 s = AArch64_TakeException 3#2 rec s.regs._PC 0 before := by
  let a := bumpState 1709 s
  have pc := thisInstrAddr_run s
  have hRec : ∃ r u, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap a = .ok r u ∧
      Same a u ∧ r.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ r.pavalid = false :=
    ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨r, u, hR, hSu, hKind, hNoPa⟩ := hRec
  obtain ⟨cond, before, hC, hSb⟩ := condSyndrome_ok u (hSu.1 ▸ a64) (hSu.1 ▸ aa64)
  refine ⟨{ r with syndrome := Sail.BitVec.updateSubrange r.syndrome 24 20 cond }, before,
    ⟨hSb.1.trans hSu.1, hSb.2.1.trans hSu.2.1, hSb.2.2.1.trans hSu.2.2.1,
     hSb.2.2.2.trans hSu.2.2.2⟩, hKind, hNoPa, ?_⟩
  unfold AArch64_AdvSIMDFPAccessTrap
  simp only [Bind.bind, EStateM.bind, pc, occLabel_run, pure, EStateM.pure, EL1,
    show (3#2 == (1#2 : BitVec 2)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  change (ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap >>= fun r =>
    ConditionSyndrome () >>= fun c =>
      AArch64_TakeException 3#2 { r with syndrome := Sail.BitVec.updateSubrange r.syndrome 24 20 c }
        s.regs._PC 0) a = _
  rw [Regime.bind_okS hR, Regime.bind_okS hC]

theorem systemAccessTrap3_7_handoff (s : State)
    (el0 : s.regs.PSTATE.EL = EL0) (h3 : haveEL s.regs 3#2 = true)
    (a64 : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ (rec : ExceptionRecord) (before : State),
      Same s before ∧ rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ rec.pavalid = false ∧
      AArch64_SystemAccessTrap 3#2 7 s = AArch64_TakeException 3#2 rec s.regs._PC 0 before := by
  have hEL := Regime.haveEL_run 3#2 s
  rw [h3] at hEL
  have pc := thisInstrAddr_run s
  let t := bumpState 2414 s
  have hSyn : ∃ r u, ExceptionSyndrome .Exception_AdvSIMDFPAccessTrap t = .ok r u ∧
      Same t u ∧ r.exceptype = .Exception_AdvSIMDFPAccessTrap ∧ r.pavalid = false :=
    ⟨_, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨r, u, hR, hSu, hKind, hNoPa⟩ := hSyn
  obtain ⟨cond, before, hC, hSb⟩ := condSyndrome_ok u (hSu.1 ▸ a64) (hSu.1 ▸ aa64)
  refine ⟨{ r with syndrome := Sail.BitVec.updateSubrange r.syndrome 24 20 cond }, before,
    ⟨hSb.1.trans hSu.1, hSb.2.1.trans hSu.2.1, hSb.2.2.1.trans hSu.2.2.1,
     hSb.2.2.2.trans hSu.2.2.2⟩, hKind, hNoPa, ?_⟩
  unfold AArch64_SystemAccessTrap AArch64_SystemAccessTrapSyndrome
  simp only [Bind.bind, EStateM.bind, pure, EStateM.pure, hEL, EL0,
    show (3#2 != (0#2 : BitVec 2)) = true from rfl, Bool.and_self, ↓reduceIte,
    PreSail.readReg_apply, Std.pstate_get, el0,
    show ((3#2 : BitVec 2).toNat ≥b (0#2 : BitVec 2).toNat) = true from rfl,
    show ArmFull.assert true "sail-inputs/03-v8_base.sail:33923.86-33923.87" s = .ok () s from rfl,
    pc,
    show ThisInstr () s = .ok (Register.__ThisInstr.get s.regs) s from by
      unfold ThisInstr; simp [readReg, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
        pure, EStateM.pure, bind, EStateM.bind],
    occLabel_run]
  obtain ⟨_, hU⟩ : ∃ v, undefined_ExceptionRecord (nextLabel 2414 s) () t = .ok v t := ⟨_, rfl⟩
  simp only [show bumpState 2414 s = t from rfl, hU, hR, hC]
  rfl

theorem takeException3_taken [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s before : State) (same : Same s before)
    (hUser : Debug.UserCtx s) (hOff : Debug.Off s)
    (hCfg : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hNoRme : featureAt s.regs .FEAT_RME = false)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) (h3 : haveEL s.regs 3#2 = true)
    (hKindL : EntryLivenessKind rec.exceptype ∨ rec.exceptype = .Exception_SVEAccessTrap ∨
      rec.exceptype = .Exception_SMEAccessTrap ∨ rec.exceptype = .Exception_LDST64BTrap)
    (hNoPa : rec.pavalid = false) :
    ∃ t, AArch64_TakeException 3#2 rec ret off before =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      Iesb.Receipt Iesb.entrySub 3#2 rec ret off s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  have hCtx : Iesb.EntryCtx 3#2 before :=
    IsaWitness.Std.UserView.Decode.exceptionEntry_ctx_of_available
      s before same hUser (IsaWitness.Std.UserView.S4Proofs.HaltedOff.haltedAt_of_off hOff)
      hNoRme hNoTme 3#2 (by decide) h3 (fun h => absurd h (by decide))
  have hQuiet : CatchQuiet before := catchQuiet_of_off s before hOff same
  have hEl0 : before.regs.PSTATE.EL = EL0 := by rw [same.1]; exact hUser.el0
  have hCfgB : EntryLivenessConfig before.regs := same.1 ▸ hCfg
  have hEncB : before.regs.__ThisInstrEnc ≠ .__T16 := by rw [same.1]; exact hEnc
  have hT : ∃ t, AArch64_TakeException 3#2 rec ret off before =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rcases hKindL with hBase | hSveSme
    · exact IsaWitness.Std.Exception.takeException_el0_taken 3#2 rec ret off before hCtx hQuiet hEl0
        hCfgB
        ⟨hBase, fun _ => hEncB, hNoPa⟩
    · exact takeException_el0_taken_sveSme 3#2 rec ret off before hCtx hQuiet hEl0 hCfgB
        hEncB hSveSme hNoPa
  obtain ⟨t, hTaken⟩ := hT
  have hObs := (IsaWitness.Std.Exception.Iesb.takeException_observed 3#2 rec ret off before hCtx
    hQuiet).2
    (.Error_ExceptionTaken ()) t hTaken
  have hRecS0 := receipt_transport [] (List.nil_sublist _) 3#2 rec ret off (by decide) s before t
    hUser.aarch64 same.1 same.2.1 same.2.2.1 hObs.2
  have hRecS : Iesb.Receipt Iesb.entrySub 3#2 rec ret off s t := by
    simpa only [List.append_nil] using hRecS0
  have hEd : Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
    have hE := takeException3_preserves_edscr rec ret off before t hCtx hQuiet (same.1 ▸
      hCfg.2.2.2.2.2.2.1) hTaken
    rwa [same.1] at hE
  exact ⟨t, hTaken, hRecS, hEd⟩

end IsaWitness.ModelIface.Arch.S3El3Traps
