module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Svc
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Exception.Defs.Drive

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Svc` (charter H6: definition-only module;
  the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Svc`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000


omit hMF in
/-- **E5' v2 (statement).** -/
def SvcSyndromeV2 : Prop :=
  ∀ (imm : BitVec 16) (s : State), Query (UsingAArch32 ()) s false → s.regs.«__ThisInstrEnc» ≠
      .__T16 →
    (∀ t, Same s t → Keeps (SSAdvance ()) t ()) → (∀ t, Same s t → ∃ b, Keeps (EL2Enabled ()) t b) →
    Lead (AArch64_CallSupervisor imm) s (fun Y => ∃ (el : BitVec 2) (rec : ExceptionRecord),
      rec.exceptype = .Exception_SupervisorCall ∧ rec.syndrome = imm.zeroExtend 25 ∧
      Y = AArch64_TakeException el rec (s.regs._PC + 4) 0)

end IsaWitness.Std.Exception
