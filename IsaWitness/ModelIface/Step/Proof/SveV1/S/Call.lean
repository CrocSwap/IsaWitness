/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadWalkVA
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedQuantities

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Std.SveV1
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Byte writes always enter a single aligned call, including on error. -/
theorem storeCall [IsaWitness.ModelIface.Step.StepFacts]
    [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [be : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    (s : State) (va : BitVec 64) (acc : AccessDescriptor) (v : BitVec 8)
    (kind : acc.acctype = .AccessType_SVE)
    (pre : LdstKit.BigEnd.bigEndPre s.regs)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (lse : featureAt s.regs .FEAT_LSE2 = true) :
    ∃ u, Frame s u ∧ Mem_set va 1 acc v s =
      AArch64_MemSingle_set__1 va 1 acc true false v u := by
  have al := sp.isAligned1_of va 1 (by decide) (Nat.mod_one _)
  have first := FrameOk.bind (FrameOk.occ 1646) (fun l => FrameOk.undefConstraint l)
  have second := FrameOk.bind (FrameOk.occ 1647) (fun l => FrameOk.undefBool l)
  obtain ⟨_, x, hx, fx⟩ := first s
  obtain ⟨_, y, hy, fy⟩ := second x
  have nv : (acc.acctype == AccessType.AccessType_NV2) = false := by rw [kind]; rfl
  have endian := be.bigEndian_run' _ nv y (by rw [(fx.trans fy).1]; exact pre)
  unfold runVal at little
  rw [be.bigEndian_run' _ nv s pre] at little
  rw [(fx.trans fy).1, Option.some.inj little] at endian
  let u := LdstKit.BigEnd.bigEndState y
  have fr := (fx.trans fy).trans (sp.frame_bigEndState y)
  have on : HaveLSE2Ext () u = .ok true u := by
    rw [HaveLSE2Ext, feature_run, fr.1, lse]
  have q : AllInAlignedQuantity va 1 16 u = .ok true u := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((1 : Int) ≤b 16) _ u = .ok () u by rfl)]
    exact congrArg (fun b => EStateM.Result.ok b u) (quantity_of_byte va)
  have query : (do
      if ← HaveLSE2Ext () then AllInAlignedQuantity va 1 16 else pure false : SailM Bool) u =
      .ok true u := by
    rw [bind_okS on]; exact q
  refine ⟨u, fr, ?_⟩
  unfold Mem_set
  rw [Sail.BitVec.castWidth_eq]
  unfold Mem_set__2
  dsimp only
  simp only [show ((1 : Nat) == 16) = false by rfl, al, Bool.not_true, Bool.false_eq_true,
    Bool.and_false, Bool.false_and, ite_false, ite_true, pure_bind, Sail.BitVec.castWidth_eq]
  rw [bind_okS hx, bind_okS hy, bind_okS endian]
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  erw [bind_okS query]
  simp only [ite_true]
  rfl

end IsaWitness.Std.SveV1
