/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedBytesBindV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedReadTraceV3

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

variable {W : Footprint} {sX : State} {α β : Type}

theorem pair_read_bytesV3 {x : SailM α} {k : α → SailM β} {va : BitVec 64} {h : Nat}
    (lo : BytesV3 W sX (VaRange false va h) x)
    (hi : ∀ a, BytesV3 W sX (VaRange false (BitVec.addInt va (h : Int)) h) (k a)) :
    BytesV3 W sX (VaRange false va (h + h)) (x >>= k) :=
  v3_congr (vaRange_halves false va h) (v3_bind lo hi)

theorem loop_read_bytesV3 {x : SailM α} {va : BitVec 64} {n : Nat} (hn : 1 ≤ n)
    (range : IntRange) (start : range.start = 1) (stop : range.stop = ((n - 1 : Nat) : Int))
    (step : range.step = 1) (init : α → β) (body : Int → β → SailM (ForInStep β))
    (first : BytesV3 W sX (VaRange false va 1) x)
    (each : ∀ i b, BytesV3 W sX (VaRange false (BitVec.addInt va i) 1) (body i b))
    (yields : ∀ i b s r t, body i b s = .ok r t → ∃ b', r = .yield b') :
    BytesV3 W sX (VaRange false va n) (x >>= fun a => forIn range (init a) body) := by
  refine v3_congr ?_ (v3_bind first fun a =>
    v3_forIn range (init a) body (fun i => VaRange false (BitVec.addInt va i) 1) step each yields)
  intro b
  rw [start, stop]
  exact vaRange_loop false va n hn b

end TypedMem
end IsaWitness.Std.Leak
