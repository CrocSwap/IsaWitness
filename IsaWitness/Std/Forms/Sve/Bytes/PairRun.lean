/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Pair
import all IsaWitness.Std.Forms.Sve.Bytes.Pair
import all IsaWitness.Std.Forms.Sve.Bytes.Load
public import IsaWitness.Std.Forms.Sve.Bytes.LoadRun

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open ReadyBtiStep SimdLength

theorem pair_run {p vl : Nat} (mask : BitVec p) (zt : Fin 32)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl)
    (s : State) (cfg : ExecutionConfig s.regs) (len : (vl : Int) = lengthAt s.regs)
    (bound : p * 8 ≤ vl) :
    modelLoadPair mask zt p addr acc data result s = (load mask zt p addr acc data result).run s := by
  rw [← load_run mask zt p addr acc data result s cfg len bound (by omega)]
  unfold modelLoadPair modelLoad
  simp only [bind_assoc, pure_bind]

end IsaWitness.Std.Forms.Sve.Bytes
end
