/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.Mem IsaWitness.Std.LdstKit
  IsaWitness.Std.Forms.AddSubShift
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedBKit

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]

open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Ordered.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Single.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts

def ldapurLoadProg (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
    (offset : BitVec 64) : Prog :=
  .bump 4398 <| .bump 4399 <| .bump 4400 <|
  accLDAcqPCProg (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .call (fun _ => .mem (.read (addr + offset) (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth d)) speTail

def stlurStoreProg (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) : Prog :=
  .bump 4398 <| .bump 4399 <| .bump 4400 <|
  accAcqRelProg .MemOp_STORE (Rn.toNat != 31) fun acc =>
  baseProg Rn fun addr =>
  .peek (storeData dsz Rt) fun d =>
  .call (fun _ => .mem (.write (addr + offset) (dbytes dsz) acc
    (Sail.BitVec.castWidth d))) fun _ => speTail

theorem ldapurLoad_run (dsz regsize : Nat) (signed : Bool)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64)
    (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec 64) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl dsz .MemOp_LOAD
      Rn.toNat offset false regsize false signed Rt.toNat (Rn.toNat != 31) false false s =
      (ldapurLoadProg dsz regsize signed Rn Rt offset).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl ldapurLoadProg
  dsimp only
  simp only [run_bump]
  refine (bind_dead _ _ s (bumpState 4398 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4399 (bumpState 4398 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4400 (bumpState 4399 (bumpState 4398 s))) default ?_ ?_).trans
    ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm3 : MemReady (bumpState 4400 (bumpState 4399 (bumpState 4398 s))) :=
    memReady_regs (s := s) rfl hm
  have hload : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := by decide
  have hnpref : (bne MemOp.MemOp_LOAD MemOp.MemOp_PREFETCH) = true := by decide
  simp only [hload, hnpref, ↓reduceIte, Bool.not_false, Bool.false_eq_true, pure_bind,
    accLDAcqPCProg, accDescProg_run, bind_assoc]
  refine (bind_okS (createAccDescLDAcqPC_run (Rn.toNat != 31) _
    hm3.el0 hm3.noAArch32Above hm3.aa64el0 hm3.securityEncoding hm3.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4400 (bumpState 4399 (bumpState 4398
    s))).regs)
      (bumpState 769 (bumpState 4400 (bumpState 4399 (bumpState 4398 s))))) :=
    memReady_regs (by simp [skipState_regs, bump_regs]) hm
  refine baseProg_run Rn _ _ _ hmt fun addr t' _ => ?_
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> (try omega) <;> (
    cases signed <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_map_left, run_call,
        Std.Call.run, Mem.Call.run]
      show EStateM.bind _ _ _ = _
      simp only [EStateM.bind, dbytes]
      split
      · rename_i v s' hres
        simp (config := { decide := true }) only [hres, setX, run_setRegs, loadVal, ↓reduceIte,
          Bool.false_eq_true, reduceCtorEq, pure_bind]
        refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
        · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
        show EStateM.bind _ _ _ = _
        simp only [EStateM.bind]
        first
          | rw [x_write64_total_spec _ _ _ hRt]
          | rw [x_write32_total_spec _ _ _ hRt]
        simp only []
        rw [speTail_run]
        congr 1
        split <;> rename_i hz <;>
          simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
      · rename_i e s' hres
        simp only [hres]))

theorem stlurStore_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (regsize : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl dsz .MemOp_STORE
      Rn.toNat offset false regsize false false Rt.toNat (Rn.toNat != 31) false false s =
      (stlurStoreProg dsz Rn Rt offset).run s := by
  unfold execute_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl stlurStoreProg
  dsimp only
  simp only [run_bump]
  refine (bind_dead _ _ s (bumpState 4398 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4399 (bumpState 4398 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4400 (bumpState 4399 (bumpState 4398 s))) default ?_ ?_).trans
    ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hm3 : MemReady (bumpState 4400 (bumpState 4399 (bumpState 4398 s))) :=
    memReady_regs (s := s) rfl hm
  have hnl : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  have hst : (MemOp.MemOp_STORE == MemOp.MemOp_STORE) = true := by decide
  have hnpref : (bne MemOp.MemOp_STORE MemOp.MemOp_PREFETCH) = true := by decide
  simp only [hnl, hst, hnpref, ↓reduceIte, Bool.not_false, Bool.false_eq_true, pure_bind,
    accAcqRelProg, accDescProg_run, bind_assoc]
  refine (bind_okS (createAccDescAcqRel_run .MemOp_STORE (Rn.toNat != 31) _
    hm3.el0 hm3.noAArch32Above hm3.aa64el0 hm3.securityEncoding hm3.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4400 (bumpState 4399 (bumpState 4398
    s))).regs)
      (bumpState 769 (bumpState 4400 (bumpState 4399 (bumpState 4398 s))))) :=
    memReady_regs (by simp [skipState_regs, bump_regs]) hm
  refine baseProg_run Rn _ _ _ hmt fun addr t' _ => ?_
  have hRt := Rt.isLt
  rcases hd with rfl | rfl | rfl | rfl <;> (
    simp only [bind_assoc, bind_map_left, run_peek, run_call, Std.Call.run, Mem.Call.run, pure_bind]
    first
      | refine (bind_okS (x_read8_total_spec _ _ hRt)).trans ?_
      | refine (bind_okS (x_read16_total_spec _ _ hRt)).trans ?_
      | refine (bind_okS (x_read32_total_spec _ _ hRt)).trans ?_
      | refine (bind_okS (x_read64_total_spec _ _ hRt)).trans ?_
    simp (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq,
      dbytes]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i v s' hres
      simp only [hres]
      exact speTail_run s'
    · rename_i e s' hres
      simp only [hres])

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedBKit
