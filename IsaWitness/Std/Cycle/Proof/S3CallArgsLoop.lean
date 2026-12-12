module
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
public import IsaWitness.Std.Kit.LoadStore.RangeTransfer

/-! # Loop-invariant `CallArgs` rules for `RangeTransfer` loops (decision 239)

`ca_range` (S3CallArgsAuto) closes a `RangeTransfer.program` loop under the guard `True`, so a loop body whose
calls need a fact about the registers (the SIMD structure loads/stores: the memory descriptor peeked before the
loop must agree with the call state's EL, security state and TME flag) cannot be closed. These rules carry a guard
invariant `Gi` (a fact about the registers that every step keeps) and an accumulator invariant `Inv` through the loop.
-/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

namespace IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
set_option autoImplicit false

public section

/-- **Loop rule with a guard and an accumulator invariant**: if every step, entered under `Gi` with an accumulator
satisfying `Inv`, meets the call conditions whenever its continuation does for every `Inv` accumulator, and the exit
meets them for every `Inv` accumulator, then so does the whole loop. -/
theorem ca_programFromInv {α : Type} (Gi : Regs → Prop) (Inv : α → Prop) (start n : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, Inv a → (∀ v, Inv v → (k v).CallArgs ExcArgsOK Gi) → (step i a k).CallArgs ExcArgsOK Gi)
    (h0 : Inv accum) (finish : ∀ a, Inv a → (next a).CallArgs ExcArgsOK Gi) :
    (RangeTransfer.programFrom start n step accum next).CallArgs ExcArgsOK Gi := by
  induction n generalizing start accum with
  | zero => exact finish accum h0
  | succ n ih => exact each start accum _ h0 (fun v hv => ih (start + 1) v hv)

/-- `ca_programFromInv` from index 0 (`RangeTransfer.program`). -/
theorem ca_programInvAcc {α : Type} (Gi : Regs → Prop) (Inv : α → Prop) (count : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, Inv a → (∀ v, Inv v → (k v).CallArgs ExcArgsOK Gi) → (step i a k).CallArgs ExcArgsOK Gi)
    (h0 : Inv accum) (finish : ∀ a, Inv a → (next a).CallArgs ExcArgsOK Gi) :
    (RangeTransfer.program count step accum next).CallArgs ExcArgsOK Gi :=
  ca_programFromInv Gi Inv 0 count step accum next each h0 finish

/-- **Decision 239, as approved**: the loop rule with a guard invariant only. -/
theorem ca_programFrom {α : Type} (Gi : Regs → Prop) (start n : Nat) (step : Nat → α → (α → Prog) → Prog)
    (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, (k v).CallArgs ExcArgsOK Gi) → (step i a k).CallArgs ExcArgsOK Gi)
    (finish : ∀ a, (next a).CallArgs ExcArgsOK Gi) :
    (RangeTransfer.programFrom start n step accum next).CallArgs ExcArgsOK Gi :=
  ca_programFromInv Gi (fun _ => True) start n step accum next
    (fun i a k _ hk => each i a k (fun v => hk v trivial)) trivial (fun a _ => finish a)

/-- **Decision 239, as approved**: `ca_programFrom` from index 0 (`RangeTransfer.program`). -/
theorem ca_programInv {α : Type} (Gi : Regs → Prop) (count : Nat) (step : Nat → α → (α → Prog) → Prog)
    (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, (k v).CallArgs ExcArgsOK Gi) → (step i a k).CallArgs ExcArgsOK Gi)
    (finish : ∀ a, (next a).CallArgs ExcArgsOK Gi) :
    (RangeTransfer.program count step accum next).CallArgs ExcArgsOK Gi :=
  ca_programFrom Gi 0 count step accum next each finish

end
end IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
