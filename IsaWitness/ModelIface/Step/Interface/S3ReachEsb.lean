/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.S3ReachEsb
set_option autoImplicit false

/-- [F] (D899): `ReachExec` fetched-word + five-register ESB transport for `esbRunR_callArgs`. -/
class Facts : Prop where
  reachExec_esb_word :
    ∀ (_ : s4_fetchInstr_stmt)
      {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
      (_ : UserReadyCycle s) (_ : CycleSynchronousEntryConfig s.regs)
      (_ : ifetchAcc s = some acc) (_ : FetchTranslationOutcome s s.regs._PC c acc)
      (_ : s.regs.PSTATE.IL = 0#1)
      (_ : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).residuals = [])
      (_ : BttNotReset s.regs)
      {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
      (_ : ReachExec s sF sX drawn w),
      (∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          s.regs._PC).alts,
        ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧
          w = readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ∧
      sX.regs.PSTATE.A = s.regs.PSTATE.A ∧
      sX.regs.FeatureImpl = s.regs.FeatureImpl ∧
      Register.SCR_EL3.get sX.regs = Register.SCR_EL3.get s.regs ∧
      Register.HCR_EL2.get sX.regs = Register.HCR_EL2.get s.regs ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get sX.regs) =
        _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs)

end IsaWitness.ModelIface.Step.S3ReachEsb
