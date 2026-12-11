/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Kit.Memory.Internal.MpamEL0

/-!
# S3 write side (c): the cycle end after a write-side data abort

`entry_syncEnd_from` with the fetch prelude's footprint generalized: its premises are stated at the instruction's
start `s`, and the entry state `e` (after the instruction's writes and `SEE`) needs only to keep the controls the
end of the cycle reads, named one by one: the feature set, `SCR_EL3`, `MDSCR_EL1`, `SPESampleInFlight`,
`ShouldAdvanceIT` and `EDSCR`. A write footprint `effects.writes ++ [SEE]` that touches none of them gives these by
register frames.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `entry_syncEnd` with its premises at the start state `s`, whose kept controls the entry state `e` has not
changed; the EL2 premise as the routing's `EL2Enabled` at `e`. -/
theorem entry_syncEnd_kept (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s e tE : State)
    (ctx : Exception.Iesb.EntryCtx el e) (quiet : Exception.CatchQuiet e)
    (hrun : AArch64_TakeException el rec ret off e = .error (.User (.Error_ExceptionTaken ())) tE)
    (hFI : e.regs.FeatureImpl = s.regs.FeatureImpl)
    (hSCR : Register.SCR_EL3.get e.regs = Register.SCR_EL3.get s.regs)
    (hMD : Register.MDSCR_EL1.get e.regs = Register.MDSCR_EL1.get s.regs)
    (hSPE : Register.SPESampleInFlight.get e.regs = Register.SPESampleInFlight.get s.regs)
    (hIT : Register.ShouldAdvanceIT.get e.regs = Register.ShouldAdvanceIT.get s.regs)
    (hED : Register._EDSCR.get e.regs = Register._EDSCR.get s.regs)
    (idle : Register.SPESampleInFlight.get s.regs = false)
    (noStep : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (sec : featureAt s.regs .FEAT_RME = false ∧ haveEL s.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (el2 : el = 2#2 → (Regime.el2Enabled e).1 = true)
    (hnoIT : Register.ShouldAdvanceIT.get s.regs = false)
    (hedscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    ∃ t, SyncEnd tE t ∧ EdscrOk t := by
  have feat (f : Feature) : featureAt e.regs f = featureAt s.regs f := by unfold featureAt; rw [hFI]
  have h32e : noAArch32Above e.regs := ⟨(feat _).trans h32.1, (feat _).trans h32.2.1, (feat _).trans h32.2.2⟩
  have h64e : featureAt e.regs .FEAT_AA64EL0 = true := (feat _).trans h64
  refine entry_syncEnd el hel rec ret off e tE ctx quiet hrun (hSPE.trans idle) (by rw [hMD]; exact noStep)
    ((feat _).trans sec.1) (by simpa only [haveEL, feat] using sec.2.1) (by rw [hSCR]; exact sec.2.2) h32e h64e
    ?_ (hIT.trans hnoIT) (by rw [hED]; exact hedscr)
  intro at2
  have query := Regime.el2Enabled_run e
  rw [el2 at2] at query
  have canonical := IsaWitness.Std.Mem.el2_run e.regs h32e h64e e rfl
  exact (EStateM.Result.ok.inj (canonical.symm.trans query)).1

end

end IsaWitness.Std.Cycle.Proof
