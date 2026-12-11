module
public import IsaWitness.Std.Arch.Exception.Internal.Stmts
public import IsaWitness.Std.Arch.Exception.Defs.Drive

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Svc` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Svc`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- `X` at `s` behaves as some `Y` with property `P`, run at a state with the same registers, memory, tags and
events (only the choice counters may differ). -/
def Lead (X : SailM Unit) (s : State) (P : SailM Unit → Prop) : Prop :=
  ∃ (Y : SailM Unit) (s' : State), P Y ∧ Same s s' ∧ X s = Y s'

/-- **E5' v2 (statement).** -/
def SvcSyndromeV2 : Prop :=
  ∀ (imm : BitVec 16) (s : State), Query (UsingAArch32 ()) s false → s.regs.«__ThisInstrEnc» ≠ .__T16 →
    (∀ t, Same s t → Keeps (SSAdvance ()) t ()) → (∀ t, Same s t → ∃ b, Keeps (EL2Enabled ()) t b) →
    Lead (AArch64_CallSupervisor imm) s (fun Y => ∃ (el : BitVec 2) (rec : ExceptionRecord),
      rec.exceptype = .Exception_SupervisorCall ∧ rec.syndrome = imm.zeroExtend 25 ∧
      Y = AArch64_TakeException el rec (s.regs._PC + 4) 0)

end IsaWitness.Std.Exception
