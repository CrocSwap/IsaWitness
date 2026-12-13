/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.SveStoreProof
public import IsaWitness.ModelIface.Arch.Fetch.SveFetchTransport
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreUnaligned

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem unalignedFaults_runV2 {s u : State} {acc : AccessDescriptor} {va : BitVec 64} {n : Int} {c :
    Cfg}
    (I : InScopeV2 s va acc c) (A : StoreAccV2 acc) (M : MemPremises s) (hu : u.regs = s.regs) :
    Runs (AArch64_UnalignedAccessFaults acc va n) u (fun b u' => b = false ∧ Frame u u') := by
  unfold AArch64_UnalignedAccessFaults
  refine Runs.bind (runs_of_runVal (alignmentEnforced_det s I.execEL0) M.noAlignCheck hu fun u1
      f1 => ?_)
  have hg : (acc.acctype == AccessType.AccessType_GCS) = false := by
      rcases A.gpr with h | h | h <;> rw [h] <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, hg, A.plain.1, A.plain.2.1, A.plain.2.2.1,
      A.plain.2.2.2.1,
    A.plain.2.2.2.2.1, A.plain.2.2.2.2.2, I.plain.2.2.2.1, Bool.or_false]
  exact Runs.pure ⟨rfl, f1⟩

theorem memSet2_unalignedQ_runV2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n
    : Nat}
    (hi : Bool) (v : BitVec (n * 8)) (I : InScopeV2 s va acc c) (A : StoreAccV2 acc) (M :
        MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = false) (hq : inQuantity16
        va n)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc false) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
        assumption) :
    Runs (Mem_set__2 va n acc false hi v) s
      (fun _ s' => StorePost s (translate c (memOf s) (accessOf acc false) va) c.ee n (BitVec.cast
                     (by omega) v) s') := by
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [A.be] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have hA : IsAligned__1 va (n : Int) = false := isAligned1_false va n hn hal
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  rw [Mem_set__2.eq_def]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_false, hasimd, Bool.false_and, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  refine Runs.bind ((unalignedFaults_runV2 I A M Dr).mono fun b t4' h4 => ?_)
  obtain ⟨rfl, f4'⟩ := h4
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have F4' := F4.trans f4'
  obtain ⟨Dr', -, -, -, -, -, -⟩ := F4'.trans (Frame.refl _)
  rw [A.be]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4' (by rw [Dr']; exact I.execEL0) (by
      rw [Dr']; exact I.aarch64)
    (by rw [Dr']; exact I.noA32) (by rw [Dr']; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4'.regs = false := by rw [Dr']; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4'.trans (frame_bigEndState t4')
  obtain ⟨Er, Em, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have I5 := inScope_same_regs_memV2 I Er Em
  have hmem5 : memOf (LdstKit.bigEndState t4') = memOf s := by unfold memOf; rw [Em]
  have hlse5 : featureAt (LdstKit.bigEndState t4').regs .FEAT_LSE2 = true := by
      rw [Er]; exact M.lse2
  have hmte5 : featureAt (LdstKit.bigEndState t4').regs .FEAT_MTE2 = false := by
      rw [Er]; exact M.noMTE2
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hsz : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.ofOk (v := true)
    (by unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, hlse5]) ?_))
  · simp only [↓reduceIte]
    unfold AllInAlignedQuantity
    refine Runs.bind (Runs.assert h16 (Runs.pure ?_))
    unfold inQuantity16 at hq
    simp only [hq, ↓reduceIte]
    refine Runs.bind (Runs.assert hsz ?_)
    have hall5 : ∀ alt ∈ (translate c (memOf (LdstKit.bigEndState t4')) (accessOf acc false)
        va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^
            56 := by
      rw [hmem5]; exact hall
    refine (storeSingle_runV2 false _ I5 A hlse5 hmte5 hn hq hall5).mono fun _ s' h => ?_
    rw [hmem5, Sail.BitVec.castWidth_eq, castWidth_eq_cast (by omega)] at h
    exact StorePost.before F5 h

end IsaWitness.Std.Mem.Store
end
