/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureLaneFault
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructure.Defs

/-! # User Lane L5B (`M3`): `StructureStoreOrder` — `ErrorOrder` for SIMD store progs (D1124) -/

@[expose] public noncomputable section

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.SimdReg IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Lanes

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem errorOrder_fpTrap (el : BitVec 2) : ErrorOrder (fpTrap el) := by
  unfold fpTrap
  exact Or.inl ⟨fun _ => id, fun _ => trivial⟩

theorem errorOrder_checkEL3 {p : Prog} (h : ErrorOrder p) : ErrorOrder (checkEL3 p) := by
  unfold checkEL3 testRegs
  exact ⟨⟨trivial, errorOrder_fpTrap _⟩, h⟩

theorem errorOrder_checkCptr {p : Prog} (h : ErrorOrder p) : ErrorOrder (checkCptr p) := by
  unfold checkCptr
  apply errorOrder_askEL2; intro b; cases b
  · exact errorOrder_checkEL3 h
  · unfold afterEL2Query testRegs
    exact ⟨⟨errorOrder_fpTrap _, errorOrder_checkEL3 h⟩,
      ⟨errorOrder_fpTrap _, errorOrder_checkEL3 h⟩⟩

theorem errorOrder_checkFpen {p : Prog} (h : ErrorOrder p) : ErrorOrder (checkFpen p) := by
  unfold checkFpen
  apply errorOrder_askHost; intro b; cases b
  · exact ⟨errorOrder_fpTrap _, errorOrder_checkCptr h⟩
  · exact errorOrder_checkCptr h

theorem errorOrder_enterStreamingTrap (el : BitVec 2) : ErrorOrder (enterStreamingTrap el) := by
  unfold enterStreamingTrap
  exact fun _ _ _ => Or.inl ⟨fun _ => id, fun _ => trivial⟩

theorem errorOrder_streamingTrap : ErrorOrder streamingTrap := by
  unfold streamingTrap
  apply errorOrder_askEL2; intro b; cases b
  · exact errorOrder_enterStreamingTrap _
  · exact ⟨errorOrder_enterStreamingTrap _, errorOrder_enterStreamingTrap _⟩

theorem errorOrder_checkStreaming {p : Prog} (h : ErrorOrder p) :
    ErrorOrder (checkStreaming p) := by
  unfold checkStreaming testRegs
  refine ⟨errorOrder_askFullA64 fun b => ?_, h⟩
  cases b
  · exact errorOrder_streamingTrap
  · exact h

theorem errorOrder_checkAdvSimd {p : Prog} (h : ErrorOrder p) : ErrorOrder (checkAdvSimd p) :=
  errorOrder_checkFpen (errorOrder_checkStreaming h)

theorem errorOrder_structureBaseProg (sites : List Nat) (load : Bool) (rn : BitVec 5) (tag : Bool)
    {k : AccessDescriptor → BitVec 64 → Prog} (h : ∀ a b, ErrorOrder (k a b)) :
    ErrorOrder (structureBaseProg sites load rn tag k) :=
  errorOrder_checkAdvSimd <| errorOrder_bumps sites <|
    errorOrder_accASIMDProg _ false tag fun a => errorOrder_baseProg rn fun b => h a b

theorem errorOrder_speSIMDFPTail : ErrorOrder speSIMDFPTail :=
  errorOrder_of_calls_raises speSIMDFPTail_quiet.1 speSIMDFPTail_quiet.2

/-- 3-level nested store loop `ErrorOrder` (covers St1–St4 multiple & multiple-post transfers). -/
theorem errorOrder_storeTripleLoop (reps elts regs : Nat)
    (stepReg : Nat → Nat → Nat → (BitVec 64 × Fin 32) → ((BitVec 64 × Fin 32) → Prog) → Prog)
    (hreg : ∀ r e j st next, (∀ v, ErrorOrder (next v)) → ErrorOrder (stepReg r e j st next))
    (rtOf : Nat → Fin 32) (off0 : BitVec 64) {k : BitVec 64 → Prog}
    (hk : ∀ v, ErrorOrder (k v)) :
    ErrorOrder (RangeTransfer.program reps
      (fun r pos rest =>
        RangeTransfer.program elts
          (fun e p next =>
            RangeTransfer.program regs (stepReg r e) (p, rtOf r) (fun c => next c.1))
          pos rest)
      off0 k) := by
  apply errorOrder_range
  · intro r pos rest hrest
    apply errorOrder_range
    · intro e p next hnext
      apply errorOrder_range
      · intro j cur cont hcont
        exact hreg r e j cur cont hcont
      · intro c; exact hnext c.1
    · exact hrest
  · exact hk

theorem errorOrder_eodW (bti : Bool) {p : Prog} (h : ErrorOrder p) :
    ErrorOrder (EodCases.eodW bti p) := by
  unfold EodCases.eodW EodCases.bteCall
  cases bti
  · exact h
  · exact ⟨Or.inl ⟨fun _ => id, fun _ => h⟩, h⟩

theorem errorOrder_btiDecodePrefix (see : Int) (ks : List Nat) {p : Prog} (h : ErrorOrder p) :
    ErrorOrder (BtiStep.decodePrefix see ks p) :=
  errorOrder_setRegs_see (errorOrder_bumps ks h)

end IsaWitness.Cycle.Proof.User.Faults
