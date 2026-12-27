/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.VectorLoad

/-! Store grants for an individual SIMD element. Distinct addresses in
a short interval have distinct page offsets, even across page boundaries. -/
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall_at_exec)
open IsaWitness.Release.Export.KitMem (WriteNoAlias)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.SvebM1b
open KitMem KitStoreVec
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
attribute [local instance] IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

private theorem pageOffset (c : Translate.Cfg) (l b d : Nat) (x : BitVec 64) :
    c.outputAddr l b d x % 2^12 = x.toNat % 2^12 := by
  let k := granuleBits c.tgx + stride c.tgx * (3 - l) +
    (if c.contiguous l d then contiguousLog c.tgx l else 0)
  have min : 12 ≤ granuleBits c.tgx := by cases c.tgx <;> decide
  have bound : 12 ≤ k := by unfold k; omega
  change (((b >>> k) <<< k) ||| (x.toNat % 2^k)) % 2^12 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : i < 12
  · have hi : i < k := by omega
    have hn : ¬ k ≤ i := by omega
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, hi, hn]
  · simp [h]

theorem paOffset {st : State} {x : BitVec 64} {pa : Nat}
    (h : el0ReadPA? st x = some pa) : pa % 2^12 = x.toNat % 2^12 := by
  let p := (inferInstance : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts)
  unfold el0ReadPA? at h
  cases hc : cfgAt st x with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    let ac : Access := ⟨false, true, false, true⟩
    change (okResult (translate c (memOf st) ac x)).bind (fun v => some v.1) = some pa at h
    rcases p.translate_cases c (memOf st) ac x with bad | ⟨good, r, k, l, hw⟩ |
        ⟨good, r, l, a, d, t, hw⟩
    · rw [p.translate_noleaf c _ _ _ bad] at h
      cases h
    · rw [p.translate_walkErr c _ _ _ good hw] at h
      cases h
    · obtain ⟨al, pf, idv, afw, dbw, hal, -, hidv, -, hdb, eq⟩ :=
        p.translate_ok_shape c (memOf st) ac x good hw
      have a0 : al = false := by simp [hal, ac]
      have d0 : idv = false := by simp [hidv, ac]
      have b0 : dbw = false := by simp [hdb, ac]
      rw [eq, a0, d0, b0] at h
      cases pf with
      | false =>
        cases h
        exact pageOffset _ _ _ _ _
      | true => cases afw <;> cases h

end IsaWitness.Release.Export.Walk.Simd
end
