/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSplitPage

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open Base

private def lowOk (a : Alt) : Bool :=
  match a.outcome with
  | .ok pa _ _ _ => pa == 0x20ff8 && a.update.isNone
  | _ => false

theorem low_leaf {alt : Alt}
    (ha : alt ∈ (translate (cfg 0xff8#64) (memOf initial) (accessOf simd true) 0xff8#64).alts) :
    (∃ a g p, alt.outcome = .ok 0x20ff8 a g p) ∧ alt.update = none := by
  rw [initial_mem] at ha
  have chk : (translate (cfg 0xff8#64) (fun x => (peekByte x).getD 0) (accessOf simd true)
    0xff8#64).alts.all
      lowOk = true := by decide +kernel
  have ok := List.all_eq_true.mp chk alt ha
  unfold lowOk at ok
  split at ok
  · rename_i pa a g p e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
    exact ⟨⟨a, g, p, by rw [e, ok.1]⟩, ok.2⟩
  · cases ok


private def faulted (a : Alt) : Bool :=
  match a.outcome with
  | .fault _ _ => true
  | _ => false

theorem high_fault :
    ∀ a ∈ (translate (cfg 0x1000#64) (memOf initial) (accessOf simd true) 0x1000#64).alts,
      ∃ k l, a.outcome = .fault k l := by
  intro a ha
  rw [initial_mem] at ha
  have check : (path 0x1000#64).alts.all faulted = true := by decide +kernel
  have fail := List.all_eq_true.mp check a ha
  unfold faulted at fail
  split at fail
  · exact ⟨_,_,by assumption⟩
  · cases fail

end IsaWitness.Release.Instruction.Lanes.Split
