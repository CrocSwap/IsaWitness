/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- `L` with the bytes of `W` made secret. -/
@[expose] def labDropMem (L : Lab) (W : Nat → Prop) : Lab :=
  { L with pubMem := fun pa => L.pubMem pa ∧ ¬ W pa }

/-- OPEN premise: a write of possibly different values leaves only the region `W` secret. -/
@[expose] def MemWritePairIn (er : Event → Event) (L : Lab) (W : Nat → Prop) : Prop :=
  MemWritePair er L (labDropMem L W)

/-- OPEN premise: a write of the same value in both runs keeps `L`. -/
@[expose] def MemWritePairEq (er : Event → Event) (L : Lab) : Prop :=
  ∀ (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (v : BitVec (n * 8)),
    PairM er L L L (fun _ _ => True) (Call.mem (Mem.Call.write va n acc v)).run
      (Call.mem (Mem.Call.write va n acc v)).run

end IsaWitness.Forms.TwoRun
