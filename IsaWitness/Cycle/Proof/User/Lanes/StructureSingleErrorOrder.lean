/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureLaneFault

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureSingleErrorOrder` — full `ErrorOrder` for `structureBaseProg`
and `loadStructureLane` (D1120) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.SimdReg IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

theorem errorOrder_fpTrap (el : BitVec 2) : ErrorOrder (fpTrap el) :=
  .inl ⟨fun _ => id, fun _ => trivial⟩

theorem errorOrder_checkEL3 {p : Prog} (h : ErrorOrder p) : ErrorOrder (checkEL3 p) :=
  ⟨⟨trivial, errorOrder_fpTrap EL3⟩, h⟩

theorem errorOrder_afterEL2Query {p : Prog} (h : ErrorOrder p) (enabled : Bool) :
    ErrorOrder (afterEL2Query p enabled) := by
  cases enabled
  · exact errorOrder_checkEL3 h
  · exact ⟨⟨errorOrder_fpTrap EL2, errorOrder_checkEL3 h⟩,
      ⟨errorOrder_fpTrap EL2, errorOrder_checkEL3 h⟩⟩

theorem errorOrder_checkCptr {p : Prog} (h : ErrorOrder p) : ErrorOrder (checkCptr p) :=
  errorOrder_askEL2 (errorOrder_afterEL2Query h)

theorem errorOrder_checkFpen {p : Prog} (h : ErrorOrder p) : ErrorOrder (checkFpen p) :=
  errorOrder_askHost fun host => by
    cases host
    · exact ⟨errorOrder_fpTrap EL1, errorOrder_checkCptr h⟩
    · exact errorOrder_checkCptr h

theorem errorOrder_enterStreamingTrap (el : BitVec 2) : ErrorOrder (enterStreamingTrap el) :=
  fun _ _ _ => .inl ⟨fun _ => id, fun _ => trivial⟩

theorem errorOrder_streamingTrap : ErrorOrder streamingTrap :=
  errorOrder_askEL2 fun enabled => by
    cases enabled
    · exact errorOrder_enterStreamingTrap EL1
    · exact ⟨errorOrder_enterStreamingTrap EL2, errorOrder_enterStreamingTrap EL1⟩

theorem errorOrder_checkStreaming {p : Prog} (h : ErrorOrder p) :
    ErrorOrder (checkStreaming p) :=
  ⟨errorOrder_askFullA64 fun full => by
    cases full
    · exact errorOrder_streamingTrap
    · exact h, h⟩

theorem errorOrder_checkAdvSimd {p : Prog} (h : ErrorOrder p) :
    ErrorOrder (checkAdvSimd p) :=
  errorOrder_checkFpen (errorOrder_checkStreaming h)

theorem errorOrder_structureBaseProg (sites : List Nat) (ld : Bool) (rn : BitVec 5) (tag : Bool)
    {k : AccessDescriptor → BitVec 64 → Prog} (h : ∀ a b, ErrorOrder (k a b)) :
    ErrorOrder (structureBaseProg sites ld rn tag k) :=
  errorOrder_checkAdvSimd <| errorOrder_bumps sites <|
    errorOrder_accASIMDProg (structureOp ld) false tag fun acc =>
      errorOrder_baseProg rn (h acc)

theorem errorOrder_loadStructureLane_of_writeV (sz : StructureSize) (e : Nat) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) {k : Prog}
    (hw : ∀ (f : Regs → BitVec sz.bits),
      (SimdReg.writeV rt f).Calls [] ∧ (SimdReg.writeV rt f).Raises [])
    (hk : k.Calls [] ∧ k.Raises []) :
    ErrorOrder (loadStructureLane sz e rt addr acc k) := by
  intro current
  refine .inl ⟨fun _ => id, fun lane => ?_⟩
  have h1 := hw (fun _ => structureElemPut sz e current lane)
  exact errorOrder_of_calls_raises (thenProg_calls h1.1 hk.1) (thenProg_raises h1.2 hk.2)

end IsaWitness.Cycle.Proof.User.Lanes
