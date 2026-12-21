/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryLoadTerminalDefs
public import IsaWitness.ModelIface.Step.Shims

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.ModelIface.Model
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
section WithStepFacts
variable [IsaWitness.ModelIface.Step.StepFacts]
/-- Concrete data-abort witness: an actual faulting translation alternative `alt`, a matching
`FaultRecord` with `fault.access = acc`, the exact pre-abort state `before` (`before.regs = s.regs`
and `before.mem = applyUpdate c.ee s.mem alt.update`), and `AArch64_Abort va fault before` taking
the exception to `final`. -/
def DataAbortWitness (s : State) (c : Cfg) (acc : AccessDescriptor)
    (aligned : Bool) (va : BitVec 64) (final : State) : Prop :=
  ∃ (fault : FaultRecord) (before : State) (alt : Alt),
    alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts ∧
    (∃ kind level, alt.outcome = .fault kind level) ∧
    Exception.TranslationFaultShape fault ∧ fault.access = acc ∧
    before.regs = s.regs ∧ before.mem = applyUpdate c.ee s.mem alt.update ∧
    AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final

/-- Data-abort entry predicate carrying the exact pre-abort state `before` (`before.regs = s.regs`
and `before.mem = applyUpdate c.ee s.mem alt.update` for a faulting `alt` of the translation),
with `AArch64_Abort` determining `ELR` and exception target EL (no fixed EL1 assumption). -/
def DataAbortEntryMem (terminal : State → Prop) (s : State) (c : Cfg) (acc : AccessDescriptor)
    (aligned : Bool) (va : BitVec 64) : Prop :=
  ∀ (fault : FaultRecord) (before : State) (alt : Alt),
    alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts →
    (∃ kind level, alt.outcome = .fault kind level) →
    Exception.TranslationFaultShape fault → fault.access = acc →
    before.regs = s.regs → before.mem = applyUpdate c.ee s.mem alt.update →
    ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
      terminal final

end WithStepFacts
end IsaWitness.Std.Translate.Proof
