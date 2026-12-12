/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Mask.Active
public import IsaWitness.Std.Forms.Sve.Bytes.Walk
public import IsaWitness.Std.Forms.Sve.Fill.Defs
public import IsaWitness.Std.Forms.Sve.Write.Vector

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def loadStep {p vl : Nat} (mask : BitVec p) (addr : Int → BitVec 64) (acc : AccessDescriptor)
    (i : Nat) (b : BitVec 8 × BitVec vl) (k : BitVec 8 × BitVec vl → Prog) : Prog :=
  if Mask.active mask 8 i then
    .call (fun _ => .mem (.read (addr i) 1 acc)) fun data =>
      k (data, Fill.put i data b.2)
  else k (b.1, Fill.put i 0#8 b.2)

def load {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) : Prog :=
  walk (loadStep mask addr acc) (fun b => Write.writeZ zt b.2) lanes 0 (data, result)

noncomputable def modelLoadStep {p vl : Nat} (mask : BitVec p)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (i : Int)
    (b : BitVec 8 × BitVec vl) : SailM (BitVec 8 × BitVec vl) := do
  let (data, result) := b
  if ← ActivePredicateElement mask i 8 then
    let v ← ((Sail.BitVec.castWidth) <$> Mem_read (addr i) 1 acc : SailM (BitVec 8))
    let data : BitVec 8 := Sail.BitVec.castWidth v
    let w ← ((Sail.BitVec.castWidth) <$> Extend data 8 true : SailM (BitVec 8))
    let out ← Elem_set result i 8 (Sail.BitVec.castWidth w)
    pure (data, out)
  else
    let out ← Elem_set result i 8 (Sail.BitVec.castWidth (Zeros (n := 8)))
    pure (data, out)

noncomputable def modelLoad {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) :
    SailM Unit := do
  let mut b := (data, result)
  for i in [0:lanes -i 1:1]i do
    b ← modelLoadStep mask addr acc i b
  Z_set zt.val vl (Sail.BitVec.castWidth b.2)

end IsaWitness.Std.Forms.Sve.Bytes
end
