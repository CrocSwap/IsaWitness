/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.ByteRanges.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ByteRanges

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ByteRanges
set_option autoImplicit false

theorem accBytes_one :
    ∀ (w : Bool) (va : BitVec (64 : Nat)) (n : Nat) (b : IsaWitness.Std.Leak.VByte),
      Iff
        (Membership.mem.{0, 0}
          (IsaWitness.Std.Leak.accBytes
            (List.cons.{0} (Prod.mk.{0, 0} w (Prod.mk.{0, 0} va n)) List.nil.{0}))
          b)
        (IsaWitness.Std.Leak.VaRange w va n b) :=
  @_root_.IsaWitness.Std.Leak.accBytes_one

theorem traceBytes_one :
    ∀ (va : BitVec (64 : Nat)) (n : Nat) (w : Bool) (b : IsaWitness.Std.Leak.VByte),
      Iff
        (Membership.mem.{0, 0}
          (IsaWitness.Std.Leak.traceBytes
            (List.cons.{0} (Prod.mk.{0, 0} (Option.some.{0} va.toNat) (Prod.mk.{0, 0} n w))
              List.nil.{0}))
          b)
        (IsaWitness.Std.Leak.VaRange w va n b) :=
  @_root_.IsaWitness.Std.Leak.traceBytes_one

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ByteRanges
