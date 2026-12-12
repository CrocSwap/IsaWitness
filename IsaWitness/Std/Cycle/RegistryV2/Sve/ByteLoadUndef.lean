/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSveUndefSafe
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Std.Cycle.RegistryV2.Sve.PtrueUndef
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Forms.Sve.Ld1bBi
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
public section


theorem selectBaseUndefSafe (rn : BitVec 5) (active : Bool) {idle fetch : Prog}
    (hi : ProgUndefSafe idle) (hf : ProgUndefSafe fetch) :
    ProgUndefSafe (selectBase rn active idle fetch) := by
  have sp {k : Prog} (h : ProgUndefSafe k) : ProgUndefSafe (LdstKit.spCheckProg k) :=
    ⟨fun _ => h,h⟩
  unfold selectBase
  split
  · split
    · refine ⟨trivial,?_⟩
      intro check
      cases check
      · exact hi
      · exact sp hi
    · exact hi
  · split
    · exact sp hf
    · exact hf

theorem byteLoadUndefSafe {p vl : Nat} (mask : BitVec p) (z : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (init : BitVec vl) :
    ProgUndefSafe (load mask z lanes addr acc data init) := by
  have all (n i : Nat) (b : BitVec 8 × BitVec vl) :
      ProgUndefSafe (walk (loadStep mask addr acc) (fun r => Write.writeZ z r.2) n i b) := by
    induction n generalizing i b with
    | zero =>
      rw [walk]
      apply lengthUndefSafe
      exact ⟨trivial,fun _ => trivial⟩
    | succ n ih =>
      rw [walk,loadStep]
      split
      · exact fun _ => ih _ _
      · exact ih _ _
  exact all lanes 0 (data,init)

end
end IsaWitness.Std.RegistryV2.Sve
