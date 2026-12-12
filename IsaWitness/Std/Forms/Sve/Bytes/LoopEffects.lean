/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Effects
public import IsaWitness.Std.Forms.Sve.Bytes.Load
public import IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Effect
import all IsaWitness.Std.Forms.Sve.Bytes.Footprint
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Memory.Call

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

namespace effects
variable {ld : Bool} {ks : List Nat}

private theorem loop {β : Type} (step : Nat → β → (β → Prog) → Prog) (finish : β → Prog)
    (last : ∀ b, effects ld ks (finish b))
    (next : ∀ i b k, (∀ a, effects ld ks (k a)) → effects ld ks (step i b k))
    (n i : Nat) (b : β) : effects ld ks (walk step finish n i b) := by
  induction n generalizing i b with
  | zero => exact last b
  | succ n ih => exact next _ _ _ (ih (i+1))

theorem load_ok {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl)
    (site : 514 ∈ ks) : effects true ks (load mask zt lanes addr acc data result) := by
  unfold load
  apply loop
  · intro b
    apply setup
    unfold SimdReg.store SimdReg.storeWith
    apply choose site
    intro z
    exact ⟨.setRegs (by intro l hl; simp only [List.mem_singleton] at hl; simp [hl, loadWrites]) .done,
      .setRegs .done, .setRegs .done⟩
  intro i b k ih
  unfold loadStep
  split
  · exact ⟨.call fun v => (ih _).1, .call (by intro; simp [calls, Call.kind, Mem.Call.kind]) fun v => (ih _).2.1,
      .call fun v => (ih _).2.2⟩
  · exact ih _

theorem store_ok {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    effects false ks (store mask src w lanes addr acc) := by
  unfold store
  apply loop _ _ (fun _ => ⟨.done,.done,.done⟩)
  intro i b k ih
  unfold storeStep
  split
  · exact ⟨.call fun v => (ih v).1, .call (by intro; simp [calls, Call.kind, Mem.Call.kind]) fun v => (ih v).2.1,
      .call fun v => (ih v).2.2⟩
  · exact ih _

end effects

end IsaWitness.Std.Forms.Sve.Bytes
end
