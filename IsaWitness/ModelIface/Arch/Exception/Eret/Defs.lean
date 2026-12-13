module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Exception.Internal.Irq

/-! Definitions of `IsaWitness.Std.Arch.Exception.Eret` (charter H6: definition-only module; the
  proofs stay in `IsaWitness.Std.Arch.Exception.Eret`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- The ELR of the current level, as the model banks it. -/
def elrAt (r : Regs) : BitVec 64 :=
  if r.PSTATE.EL == 1#2 then Register.ELR_EL1.get r
  else if r.PSTATE.EL == 2#2 then Register.ELR_EL2.get r else Register.ELR_EL3.get r

/-- **E4' v2 (statement).** -/
def EretBodyV2 : Prop :=
  ∀ (s : State), s.regs.PSTATE.EL ≠ 0#2 →
    RQ s (AArch64_CheckForERetTrap false false) () → RQ s (UsingAArch32 ()) false →
    Lead (execute_aarch64_instrs_branch_unconditional_eret false false) s (fun Y =>
      Y = (return_exception (Sail.BitVec.extractLsb (elrAt s.regs) 55 0) >>= fun _ =>
        SPSR_read >>= fun spsr => AArch64_ExceptionReturn (elrAt s.regs) spsr))

/-- The stack pointer the model reads at the current level. -/
def spAt (r : Regs) : BitVec 64 :=
  if r.PSTATE.SP == 0#1 then r.SP_EL0
  else if r.PSTATE.EL == 0#2 then r.SP_EL0 else if r.PSTATE.EL == 1#2 then r.SP_EL1
  else if r.PSTATE.EL == 2#2 then r.SP_EL2 else r.SP_EL3

end IsaWitness.Std.Exception
