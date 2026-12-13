/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintFrames.Shared
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core IsaWitness.Std.Mem.CallFootprintCore
    IsaWitness.Std.Mem.CallFootprintFrames
open IsaWitness.Std.Mem.CallFootprintExtraFrames
set_option autoImplicit false

namespace IsaWitness.Std.Mem.HintFootprint

theorem writeReg_bBitVec_1 (ws : List Loc) (k : Bank_BitVec_1) (v : BitVec 1) (hk : Loc.bBitVec_1 k
    ∈ ws) :
    ObservationFrame.Preserves (outside ws) (PreSail.writeReg (Regs.ref_BitVec_1 k) v : SailM PUnit)
        := by
  intro s; funext ⟨l, hl⟩
  have hne := hl (.bBitVec_1 k) hk
  cases l with
  | bBitVec_1 k' =>
    have hneq : k ≠ k' := fun heq => by subst heq; simp [Loc.overlaps] at hne
    simp [outside, Loc.copy, PreSail.writeReg, ObservationFrame.stateOf, Regs.ref_BitVec_1,
        RegMap.set,
      hneq.symm, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  | field f => cases f <;> rfl
  | _ => rfl

/-- A frame for a smaller write set is a frame for a larger one. -/
theorem outside_mono {ws ws' : List Loc} (sub : ∀ w ∈ ws, w ∈ ws') {α : Type} {m : SailM α}
    (h : ObservationFrame.Preserves (outside ws) m) : ObservationFrame.Preserves (outside ws') m :=
        by
  intro s; funext ⟨l, hl⟩
  exact congrFun (h s) ⟨l, fun w hw => hl w (sub w hw)⟩

omit hMF in
/-- `memCallWrites` plus the hint-only state: the event register, the WFE/WFI sleep flags, and the
deferred-SError
syndrome registers ESB updates (`DISR_EL1`, `VDISR_EL2`, `HCR_EL2.VSE`, their AArch32 views, and the
dormant control register). None of them is a user location. -/
def hintWrites : List Loc :=
  memCallWrites ++ [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep,
    .bBitVec_64 .DISR_EL1, .bBitVec_64 .VDISR_EL2, .bBitVec_64 .HCR_EL2,
    .bBitVec_32 ._DISR, .bBitVec_32 ._VDISR, .bBitVec_32 ._HCR, .bBitVec_32 ._DormantCtlReg]

omit hMF in
def hintOutside : State → { l : Loc // ∀ w ∈ hintWrites, w.overlaps l = false } → Regs :=
  outside hintWrites

theorem takeException_hint (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) :
    ObservationFrame.Preserves hintOutside (AArch64_TakeException el rec ret off) :=
  outside_mono (fun _ hw => List.mem_append_left _ hw) (takeException_outside el rec ret off)

end IsaWitness.Std.Mem.HintFootprint
