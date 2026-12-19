/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.ErrorOrderKit

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureLaneFault` — `ErrorOrder` for SIMD structure prefixes/lanes -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.SimdReg IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

theorem errorOrder_accASIMDProg (memop : MemOp) (nt tag : Bool)
    {k : AccessDescriptor → Prog} (h : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (accASIMDProg memop nt tag k) :=
  fun _ => fun a => h a

theorem errorOrder_spCheckProg {k : Prog} (h : ErrorOrder k) :
    ErrorOrder (spCheckProg k) := by
  unfold spCheckProg
  exact ⟨.inl ⟨fun _ => id, fun _ => h⟩, h⟩

theorem errorOrder_baseProg (rn : BitVec 5) {k : BitVec 64 → Prog}
    (h : ∀ v, ErrorOrder (k v)) : ErrorOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact errorOrder_spCheckProg (fun v => h v)
  · exact fun v => h v

theorem errorOrder_askEL2 {k : Bool → Prog} (h : ∀ b, ErrorOrder (k b)) :
    ErrorOrder (askEL2 k) := by
  unfold askEL2 testRegs
  exact ⟨⟨⟨h true, ⟨errorOrder_bumps _ ⟨h true, h false⟩, h false⟩⟩, h true⟩, h false⟩

theorem errorOrder_askHost {k : Bool → Prog} (h : ∀ b, ErrorOrder (k b)) :
    ErrorOrder (askHost k) := by
  unfold askHost testRegs
  have h1 : ErrorOrder (askEL2 fun enabled =>
      if enabled then testRegs hostBits (k true) (k false) else k false) :=
    errorOrder_askEL2 fun b => by
      cases b
      · exact h false
      · exact ⟨h true, h false⟩
  exact ⟨⟨errorOrder_bumps _ h1, errorOrder_bumps _ h1⟩, h false⟩

theorem errorOrder_askFullA64 {k : Bool → Prog} (h : ∀ b, ErrorOrder (k b)) :
    ErrorOrder (askFullA64 k) := by
  unfold askFullA64 testRegs
  have h3 : ErrorOrder (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) :=
    ⟨h true, h false⟩
  have h2 : ErrorOrder (askEL2 fun enabled =>
      if enabled then testRegs fullA64El2
        (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) (k false)
      else testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) := by
    apply errorOrder_askEL2; intro b; cases b
    · exact h3
    · exact ⟨h3, h false⟩
  refine ⟨?_, h false⟩
  apply errorOrder_askHost; intro b; cases b
  · exact ⟨h2, h false⟩
  · exact h2

theorem errorOrder_storeLoop (n : Nat)
    (step : Nat → (BitVec 64 × Fin 32) → ((BitVec 64 × Fin 32) → Prog) → Prog)
    (hstep : ∀ j st next, (∀ v, ErrorOrder (next v)) → ErrorOrder (step j st next))
    (rt : Fin 32) (rn : BitVec 5) (post : Option (BitVec 5)) (base : BitVec 64) :
    ErrorOrder (RangeTransfer.program n step (0#64, rt)
      (fun st => structureExitProg rn post base st.1)) :=
  errorOrder_range n step (0#64, rt) _ hstep fun st =>
    errorOrder_structureExitProg rn post base st.1

end IsaWitness.Cycle.Proof.User.Lanes
