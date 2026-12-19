/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ByteAccess

public section
namespace IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-- A hardware run of one thread: its Sail event log, initial memory, the byte the hardware
returned for each read byte, and the deployment's single-threaded predicate. -/
structure HwTrace where
  log : List Sail.ConcurrencyInterfaceV1.Event
  mem : Std.ExtHashMap Nat (BitVec 8)
  obs : Fin (Thread.bytesOfLog Thread.armCls log mem 0 0).length → BitVec 8
  singleThreaded : Prop

namespace HwTrace

/-- The byte accesses of a hardware run. -/
abbrev bs (x : HwTrace) : List Thread.BAcc := Thread.bytesOfLog Thread.armCls x.log x.mem 0 0

end HwTrace
end IsaWitness.Std.MemModel.Bridge
