/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCall
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Flat.FlatLE
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedBytesReadV3

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

theorem coupleReadP [IsaWitness.ModelIface.Step.StepFacts]
    {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {pair : Bool} {v u : BitVec (n * 8)} {op : State → Call (BitVec (n *
      8))}
    {k : BitVec (n * 8) → Prog} {bytes : Nat → BitVec 8}
    (flatOp : op f = .mem (.readP va n acc pair))
    (cut : MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length [])
    (vals : ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8))
    (real : (op s).run s = .ok v t) (flat : H (op f) f = .ok u g)
    (value : u.toNat = FlatLE.leVal bytes va.toNat n)
    (agree : ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (bytes (va.toNat + i)))
    (next : CutCoupled H plainAccsR plainWritesR (k v) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f := by
  have eq : v = u := by
    apply BitVec.eq_of_toNat_eq
    rw [value]
    exact FlatLE.toNat_eq_leVal v bytes va.toNat fun i hi =>
      Option.some.inj ((vals i hi).symm.trans (agree i hi))
  subst u
  refine CutCoupled.call_ok (c := op) (k := k) (H := H) flat real ?_ next
  rw [flatOp]
  exact cut.1

end TypedMem
end IsaWitness.Std.Leak
