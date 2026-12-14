/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.B.Data
public import IsaWitness.Forms.Kit.Calls.Table
public import IsaWitness.Forms.Kit.Writes.Table
public import IsaWitness.Forms.Kit.Raises.Table
public import IsaWitness.Forms.Kit.Choices.Table
public import IsaWitness.Forms.Kit.Draws.Table



public section
namespace IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
open IsaWitness.Std IsaWitness.Std.SveV1.Bytes IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 12000

theorem walkAll {β : Type} (P : Prog → Prop)
    (step : Nat → β → (β → Prog) → Prog) (finish : β → Prog)
    (last : ∀ b, P (finish b))
    (next : ∀ i b k, (∀ a, P (k a)) → P (step i b k))
    (n i : Nat) (b : β) : P (walk step finish n i b) := by
  induction n generalizing i b with
  | zero => exact last b
  | succ n ih => exact next _ _ _ (ih (i+1))

theorem storeCalls {ls : List CallKind} {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (hc : CallKind.write ∈ ls) :
    (store mask src w lanes addr acc).Calls ls := by
  unfold store
  apply walkAll (fun p => p.Calls ls)
  · exact fun _ => .done
  intro i b k ih
  unfold storeStep
  split
  · exact .call (fun _ => hc) fun v => ih _
  · exact ih _

theorem loadCalls {ls : List CallKind} {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec
        vl) (hc : CallKind.read ∈ ls) :
    (load mask zt lanes addr acc data result).Calls ls := by
  unfold load
  apply walkAll (fun p => p.Calls ls)
  · intro b
    open IsaWitness.Forms.Kit.Calls.Rules IsaWitness.Forms.Kit.Calls.Heads in
      exact testRegs (lengthSetup true (storeWith _ (fun _ => b.2) (fun _ => vl)))
        (lengthSetup false (storeWith _ (fun _ => b.2) (fun _ => vl)))
  intro i b k ih
  unfold loadStep
  split
  · exact .call (fun _ => hc) fun v => ih _
  · exact ih _

theorem storeWritesProof {ls : List Loc} {p vl : Nat} (mask : BitVec p) (src : BitVec
    vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    (store mask src w lanes addr acc).Writes ls := by
  unfold store
  apply walkAll (fun p => p.Writes ls)
  · exact fun _ => .done
  intro i b k ih
  unfold storeStep
  split
  · exact .call fun v => ih _
  · exact ih _

theorem loadWritesProof {ls : List Loc} {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec
        vl) (hc : Loc.z zt ∈ ls) :
    (load mask zt lanes addr acc data result).Writes ls := by
  unfold load
  apply walkAll (fun p => p.Writes ls)
  · intro b
    open IsaWitness.Forms.Kit.Writes.Rules IsaWitness.Forms.Kit.Writes.Heads in
      exact testRegs (lengthSetup true (storeWith _ (fun _ => b.2) (fun _ => vl) hc))
        (lengthSetup false (storeWith _ (fun _ => b.2) (fun _ => vl) hc))
  intro i b k ih
  unfold loadStep
  split
  · exact .call fun v => ih _
  · exact ih _

theorem storeChoices {ls : List Nat} {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w
    lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    (store mask src w lanes addr acc).ChoiceSites ls := by
  unfold store
  apply walkAll (fun p => p.ChoiceSites ls)
  · exact fun _ => .done
  intro i b k ih
  unfold storeStep
  split
  · exact .call fun v => ih _
  · exact ih _

theorem loadChoices {ls : List Nat} {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec
        vl) (hc : 514 ∈ ls) :
    (load mask zt lanes addr acc data result).ChoiceSites ls := by
  unfold load
  apply walkAll (fun p => p.ChoiceSites ls)
  · intro b
    open IsaWitness.Forms.Kit.Choices.Rules IsaWitness.Forms.Kit.Choices.Heads in
      exact testRegs (lengthSetup true (storeWith _ (fun _ => b.2) (fun _ => vl) hc))
        (lengthSetup false (storeWith _ (fun _ => b.2) (fun _ => vl) hc))
  intro i b k ih
  unfold loadStep
  split
  · exact .call fun v => ih _
  · exact ih _

theorem storeRaises {ls : List RaiseKind} {p vl : Nat} (mask : BitVec p) (src : BitVec
    vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    (store mask src w lanes addr acc).Raises ls := by
  unfold store
  apply walkAll (fun p => p.Raises ls)
  · exact fun _ => .done
  intro i b k ih
  unfold storeStep
  split
  · exact .call fun v => ih _
  · exact ih _

theorem loadRaises {ls : List RaiseKind} {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) :
    (load mask zt lanes addr acc data result).Raises ls := by
  unfold load
  apply walkAll (fun p => p.Raises ls)
  · intro b
    open IsaWitness.Forms.Kit.Raises.Rules IsaWitness.Forms.Kit.Raises.Heads in
      exact testRegs (lengthSetup true (storeWith _ (fun _ => b.2) (fun _ => vl)))
        (lengthSetup false (storeWith _ (fun _ => b.2) (fun _ => vl)))
  intro i b k ih
  unfold loadStep
  split
  · exact .call fun v => ih _
  · exact ih _

theorem storeDraws  {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    (store mask src w lanes addr acc).DrawsSafe := by
  unfold store
  apply walkAll (fun p => p.DrawsSafe)
  · exact fun _ => trivial
  intro i b k ih
  unfold storeStep
  split
  · exact fun v => ih _
  · exact ih _

theorem loadDraws  {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) :
    (load mask zt lanes addr acc data result).DrawsSafe := by
  unfold load
  apply walkAll (fun p => p.DrawsSafe)
  · intro b
    open IsaWitness.Forms.Kit.Draws.Rules IsaWitness.Forms.Kit.Draws.Heads in
      exact testRegs (lengthSetup true (storeWith _ (fun _ => b.2) (fun _ => vl)))
        (lengthSetup false (storeWith _ (fun _ => b.2) (fun _ => vl)))
  intro i b k ih
  unfold loadStep
  split
  · exact fun v => ih _
  · exact ih _

end IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
