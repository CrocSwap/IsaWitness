module
public import IsaWitness.ModelIface.Arch.Translate.Defs.WalkLoopBodies
public import IsaWitness.ModelIface.Arch.Translate.Defs.WalkEnv
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Translate.Internal.Loop0

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.Loop1` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.Loop1`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Loop.WalkLoopBodies

omit hMF in
/-- The tuple the outer walk loop carries: (aligned, descriptor address, descriptor, type, fault,
s1aarch64, s2fs1mro,
skl, walk address, walk state). -/
abbrev L1 := Bool × FullAddress × BitVec 64 × DescriptorType × FaultRecord × Bool × Bool × BitVec 2
    ×
  AddressDescriptor × TTWState

omit hMF in
/-- A descriptor read of the 8 bytes at `a`, as the model logs it. -/
def IsDescRead (a : Nat) (ev : Event) : Prop := ∃ v k, ev = .memRead a 8 v k false

omit hMF in
/-- The 8 descriptor bytes at `a` are ordinary memory and all present. -/
def DescPresent (s : State) (a : Nat) : Prop :=
  a >>> 16 ≠ GIC_BASE.toNat ∧ a >>> 16 ≠ UART_BASE.toNat ∧ ∀ i < 8, ∃ b, s.mem.get? (a + i) = some b

end IsaWitness.Std.Translate.Proof
