/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb

namespace IsaWitness.ModelIface.Arch.S3TakeExcSveSme
set_option autoImplicit false

/-- [F] (D1029): `takeException_el0_taken_sveSme` widened to SVE/SME/LDST64B access traps. -/
class Facts : Prop where
  takeException_el0_taken_sveSme :
    ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
      Iesb.EntryCtx el s → CatchQuiet s →
      s.regs.PSTATE.EL = EL0 → EntryLivenessConfig s.regs →
      s.regs.«__ThisInstrEnc» ≠ .__T16 →
      (rec.exceptype = .Exception_SVEAccessTrap ∨ rec.exceptype = .Exception_SMEAccessTrap ∨
        rec.exceptype = .Exception_LDST64BTrap) →
      rec.pavalid = false →
      ∃ t, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t

end IsaWitness.ModelIface.Arch.S3TakeExcSveSme
