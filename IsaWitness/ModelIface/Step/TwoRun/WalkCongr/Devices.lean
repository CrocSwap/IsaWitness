/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Core

/-!
# Walk Congruence (b) W1 — Device, SPE, GIC, and `PhysMemRead`/`PhysMemWrite` Congruence

Single-run `WalkCongr` lemmas for the physical device hooks and memory read/write wrappers used
by the translation-table walk (`SPEStartCounter`, `SPEStopCounter`, `__ReadGIC`, `__WriteGIC`,
`gic_read_ram`, `PhysMemRead`, `PhysMemWrite`).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option linter.unusedSectionVars false

theorem congrSpeStart : WalkCongr (SPEStartCounter SPECounterPosTranslationLatency) := by
  refine congrRegStep (result := fun _ => ()) (step := fun r =>
    Register.SPESampleCounterPending.set
      (vectorUpdate (Register.SPESampleCounterPending.get r)
        SPECounterPosTranslationLatency true) r) (fun _ => rfl) ?_
  intro r1 r2 h
  refine ⟨rfl, h.pstate, h.feat, h.variant, h.b64, h.b128, h.b32, h.b2, h.bInt, h.bBool,
    ?_, h.bOptIrq, h.bSignal⟩
  intro reg hreg
  have hp := h.bVecBool32 .SPESampleCounterPending (by decide)
  by_cases heq : reg = .SPESampleCounterPending
  · subst heq
    simp [Register.SPESampleCounterPending, Regs.ref_Vector_Bool_32, RegMap.set, hp]
  · simp [Register.SPESampleCounterPending, Regs.ref_Vector_Bool_32, RegMap.set, heq,
      h.bVecBool32 reg hreg]

theorem congrSpeStop : WalkCongr (SPEStopCounter SPECounterPosTranslationLatency) := by
  refine congrRegStep (result := fun _ => ()) (step := fun r =>
    let r1 := Register.SPESampleCounterValid.set
      (vectorUpdate (Register.SPESampleCounterValid.get r)
        SPECounterPosTranslationLatency true) r
    Register.SPESampleCounterPending.set
      (vectorUpdate (Register.SPESampleCounterPending.get r1)
        SPECounterPosTranslationLatency false) r1) (fun _ => rfl) ?_
  intro r1 r2 h
  refine ⟨rfl, h.pstate, h.feat, h.variant, h.b64, h.b128, h.b32, h.b2, h.bInt, h.bBool,
    ?_, h.bOptIrq, h.bSignal⟩
  intro reg hreg
  have hv := h.bVecBool32 .SPESampleCounterValid (by decide)
  have hp := h.bVecBool32 .SPESampleCounterPending (by decide)
  by_cases heq1 : reg = .SPESampleCounterPending
  · subst heq1
    simp [Register.SPESampleCounterPending, Register.SPESampleCounterValid,
      Regs.ref_Vector_Bool_32, RegMap.set, hp]
  · by_cases heq2 : reg = .SPESampleCounterValid
    · subst heq2
      simp [Register.SPESampleCounterPending, Register.SPESampleCounterValid,
        Regs.ref_Vector_Bool_32, RegMap.set, hv]
    · simp [Register.SPESampleCounterPending, Register.SPESampleCounterValid,
        Regs.ref_Vector_Bool_32, RegMap.set, heq1, heq2, h.bVecBool32 reg hreg]

theorem congrClearActiveInterrupt (id : BitVec 32) :
    WalkCongr (__GIC_ClearActiveInterrupt id) := by
  unfold __GIC_ClearActiveInterrupt
  refine congrBind (congrRegRead Register.__GIC_Active
    (fun h => h.bOptIrq .__GIC_Active (by decide))) ?_
  intro active
  cases active with
  | none => exact congrPure ()
  | some prior =>
    change WalkCongr (if (__GIC_InterruptID prior == id) = true then
      ArmFull.writeReg Register.__GIC_Active none else pure ())
    split
    · exact congrWriteOptIrq .__GIC_Active none
    · exact congrPure ()

theorem congrWriteGic (offset : BitVec 16) (data : BitVec 32) :
    WalkCongr (__WriteGIC offset data) := by
  unfold __WriteGIC
  split <;> first
  | exact congrPure _
  | exact congrClearActiveInterrupt _
  | exact congrWrite32 .GICC_CTLR data

theorem congrAcknowledgeInterrupt : WalkCongr (__GIC_AcknowledgeInterrupt ()) := by
  unfold __GIC_AcknowledgeInterrupt
  refine congrBind (congrRegRead Register.__GIC_Pending
    (fun h => h.bOptIrq .__GIC_Pending (by decide))) ?_
  intro pending
  cases pending with
  | none => exact congrPure _
  | some intid =>
    refine congrBind (congrWriteOptIrq .__GIC_Pending none) fun _ => ?_
    exact congrBind (congrWriteOptIrq .__GIC_Active (some intid)) (fun _ => congrPure _)

theorem congrReadGic (offset : BitVec 16) (ram : WalkCongr (gic_read_ram 0x1C04#16)) :
    WalkCongr (__ReadGIC offset) := by
  unfold __ReadGIC
  split <;> first
  | exact congrPure _
  | exact congrBind ram (fun _ => ram)
  | exact congrBind congrAcknowledgeInterrupt (fun _ => congrPure _)
  | exact congrBind (congrBank32 .GICC_CTLR (by decide))
      (fun _ => congrBank32 .GICC_CTLR (by decide))

theorem congrGicReadRam (offset : BitVec 16)
    (descriptor : WalkCongr (CreateAccDescGPR .MemOp_LOAD false true false)) :
    WalkCongr (gic_read_ram offset) := by
  unfold gic_read_ram
  refine congrBind descriptor fun acc => ?_
  let pa := Sail.BitVec.zeroExtend (GIC_BASE +++ offset) 56
  let req := read_request acc none 4 (Sail.BitVec.zeroExtend pa 64) pa
  refine congrBind (m := (PreSail.sail_mem_read req : SailM _)) (congrMemRead req) ?_
  intro o
  cases o with
  | Ok value => exact congrPure value.1
  | Err _ => exact congrBind (congrAssert false _) (fun _ => congrThrow .Exit)

theorem congrPhysMemRead (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo)
    (gic : WalkCongr (__ReadGIC (Sail.BitVec.extractLsb ad.paddress.address 15 0))) :
    WalkCongr (PhysMemRead ad n acc ti) := by
  unfold PhysMemRead
  dsimp only
  split
  · exact congrBind gic (fun _ => congrPure _)
  · split
    · exact congrPure _
    · refine congrBind (m := (PreSail.sail_mem_read
        (read_request acc ti n ad.vaddress ad.paddress.address) : SailM _))
        (congrMemRead _) ?_
      intro _; exact congrPure _

theorem congrPhysMemWrite (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (value : BitVec (8 * n))
    (gic : WalkCongr (__WriteGIC (Sail.BitVec.extractLsb ad.paddress.address 15 0)
      (Sail.BitVec.castWidth value))) :
    WalkCongr (PhysMemWrite ad n acc ti value) := by
  unfold PhysMemWrite
  dsimp only
  split
  · exact congrBind gic (fun _ => congrPure _)
  · split
    · exact congrPure _
    · refine congrBind (m := (PreSail.sail_mem_write
        (write_request acc ti n ad.vaddress ad.paddress.address
          (Sail.BitVec.castWidth value)) : SailM _))
        (congrMemWrite _) ?_
      intro _; exact congrPure _

theorem congrPhysMemReadWithDevices (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo)
    (descriptor : WalkCongr (CreateAccDescGPR .MemOp_LOAD false true false)) :
    WalkCongr (PhysMemRead ad n acc ti) :=
  congrPhysMemRead ad n acc ti (congrReadGic _ (congrGicReadRam _ descriptor))

theorem congrPhysMemWriteWithDevices (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (value : BitVec (8 * n)) :
    WalkCongr (PhysMemWrite ad n acc ti value) :=
  congrPhysMemWrite ad n acc ti value (congrWriteGic _ _)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
