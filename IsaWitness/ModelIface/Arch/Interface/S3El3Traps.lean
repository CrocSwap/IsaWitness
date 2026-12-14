/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Cycle.Interface.S3.Calls
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness

@[expose] public noncomputable section

namespace IsaWitness.ModelIface.Arch.S3El3Traps
set_option autoImplicit false
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Kit.Core.ObservationFrame

/-- Closed interface for EL3 trap calls (`el3Traps_of_gapFp`, D899). -/
class Facts : Prop where
  el3_fpAccessTrap_taken :
    ∀ (u : State),
      Debug.UserCtx u → Debug.Off u →
      EntryLivenessConfig u.regs →
      featureAt u.regs .FEAT_TME = false →
      featureAt u.regs .FEAT_RME = false →
      u.regs.__ThisInstrEnc ≠ .__T16 →
      Regime.haveEL u.regs 3#2 = true →
      ∃ (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (t : State),
        AArch64_AdvSIMDFPAccessTrap 3#2 u = .error (.User (.Error_ExceptionTaken ())) t ∧
        Receipt entrySub 3#2 rec ret off u t ∧
        reportsFar rec.exceptype = false ∧
        Register._EDSCR.get t.regs = Register._EDSCR.get u.regs
  el3_systemAccessTrap7_taken :
    ∀ (u : State),
      Debug.UserCtx u → Debug.Off u →
      EntryLivenessConfig u.regs →
      featureAt u.regs .FEAT_TME = false →
      featureAt u.regs .FEAT_RME = false →
      u.regs.__ThisInstrEnc ≠ .__T16 →
      Regime.haveEL u.regs 3#2 = true →
      ∃ (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (t : State),
        AArch64_SystemAccessTrap 3#2 7 u = .error (.User (.Error_ExceptionTaken ())) t ∧
        Receipt entrySub 3#2 rec ret off u t ∧
        reportsFar rec.exceptype = false ∧
        Register._EDSCR.get t.regs = Register._EDSCR.get u.regs
  el3_takeException_taken :
    ∀ (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (u : State),
      Debug.UserCtx u → Debug.Off u →
      EntryLivenessConfig u.regs →
      featureAt u.regs .FEAT_TME = false →
      featureAt u.regs .FEAT_RME = false →
      u.regs.__ThisInstrEnc ≠ .__T16 →
      Regime.haveEL u.regs 3#2 = true →
      (EntryLivenessKind rec.exceptype ∨ rec.exceptype = .Exception_SVEAccessTrap ∨
        rec.exceptype = .Exception_SMEAccessTrap ∨ rec.exceptype = .Exception_LDST64BTrap) →
      rec.pavalid = false →
      ∃ t, AArch64_TakeException 3#2 rec ret off u = .error (.User (.Error_ExceptionTaken ())) t ∧
        Receipt entrySub 3#2 rec ret off u t ∧
        Register._EDSCR.get t.regs = Register._EDSCR.get u.regs
  reads_transport_agree :
    ∀ (q : EntryQ) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
      el ≠ 0#2 → ∀ (s e : State),
      s.regs.PSTATE.nRW = 0#1 →
      Agree entryReadLocs s.regs e.regs →
      q.Reads el rec off e → q.Reads el rec off s

  restore_compose_dedup :
    ∀ (X : Footprint) (el : BitVec 2),
      X.Pairwise Disj → X.Nodup →
      let efp := entryFootprint el (entrySub.sve ++ entrySub.brbe ++ entrySub.spe)
      let dfp := X.filter (fun l => decide (l ∉ efp))
      (efp ++ dfp).Pairwise Disj → (efp ++ dfp).Nodup →
      ∀ (s e t : Regs), X.restore s e = s → efp.restore e t = e →
      (efp ++ X).restore s t = s

  takeException_preserves_edscr :
    ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s t : State),
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) → Iesb.EntryCtx el s → CatchQuiet s →
      featureAt s.regs .FEAT_BRBE = false →
      AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t →
      t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR

end IsaWitness.ModelIface.Arch.S3El3Traps
