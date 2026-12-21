/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.FaultCutDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.StoreDoneCutSat.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedCore
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedRun.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedWriteTrace.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.WalkV3.Scope.Defs
public import IsaWitness.ModelIface.Step.UserStoreStepsDefs
import IsaWitness.ModelIface.Step.Internal.UserStoreStepsDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.WalkV3.Address
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedWriteTrace
public import IsaWitness.ModelIface.Step.Shims

/-! Retain the translation trace and the final physical write of an aligned data store. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak IsaWitness.Std.Leak.V3Scope
namespace IsaWitness.ModelIface.Step.Export.UserStoreSteps
set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 3000

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem singleCut {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat}
    (pair : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (notAtomic : acc.atomicop = false)
    (Mlse2 : featureAt s.regs .FEAT_LSE2 = true) (Mmte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (permitted : pair = true → (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (scope : TScope s) (dest : Nat)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ a g p, alt.outcome = .ok dest a g p ∧ (∀ i < n, isMMIO (dest + i) = false) ∧
        dest + n ≤ 2 ^ 56)
          :
    Runs (AArch64_MemSingle_set__1 va n acc true pair v) s
      (fun _ t => Cut s va acc n (Sail.BitVec.castWidth v) dest t) := by
  unfold AArch64_MemSingle_set__1
  refine Runs.bind (Runs.assert ?_ ?_)
  · rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.ofOk (v := true) (by
      unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, Mlse2]) ?_)
  simp only [↓reduceIte]
  have h16 : ((n : Int) ≤b 16) = true := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine Runs.bind (Runs.bind (Runs.bind (Runs.assert h16 (Runs.pure (Runs.assert hq ?_)))))
  refine Runs.bind (Runs.bind (Runs.ofOk (v := false) (by
      unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, Mmte2]) (Runs.pure ?_)))
  simp only [Bool.false_and, Bool.false_eq_true]
  refine Runs.bind (Runs.pure ?_)
  obtain ⟨ad, u, translateRun, alt, halt, evs, hag, hupd, hacc⟩ := translateAddress I
    (dataKind.elim Or.inl (fun kind => Or.inr (Or.inr kind))) true (n : Int)
  have quiet := translateAddress_walkEventV3 va acc true n I.el0 s u ad
    scope.1.1 scope.1.2 scope.2.1 scope.2.2.1 scope.2.2.2 translateRun
  refine Runs.bind ⟨ad, u, translateRun, ?_⟩
  obtain ⟨a, g, p, hok, hmm, hwrap⟩ := hall alt halt
  rw [hok] at hag
  obtain ⟨hva, hst, hpa, hps, hattr⟩ := hag
  have hf : IsFault ad = false := by unfold IsFault; rw [hst]; rfl
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have htr : acc.transactional = false := I.plain.1
  refine Runs.bind (Runs.ofOk (by unfold HaveTME; rw [Exception.isFeatureImplemented_run]) ?_)
  simp only [htr, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have hlb : leafBase acc (translate c (memOf s) (accessOf acc true) va) s = s := by
    unfold leafBase; split
    · exact regsAt_data (by rcases dataKind with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [hlb] at hupd
  obtain ⟨Ur, Um, Ue, Uc, Uy, Uo, Ut⟩ := hupd
  have hu : u.regs = s.regs := Ur
  have hmte : featureAt u.regs .FEAT_MTE2 = false := by rw [hu]; exact Mmte2
  have hspe : Register.SPESampleInFlight.get u.regs = false := by rw [hu]; exact I.noSPE
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  have hmm' : ∀ i < n, (dest + i) >>> 16 ≠ GIC_BASE.toNat ∧
      (dest + i) >>> 16 ≠ UART_BASE.toNat := by
    intro i hi
    have := hmm i hi
    unfold isMMIO at this
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
    exact this
  have hGB : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)).toNat =
      GIC_BASE.toNat := by decide
  have hUB : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)).toNat =
      UART_BASE.toNat := by
    decide
  have h0 := hmm' 0 hn1
  rw [Nat.add_zero, ← hpa] at h0
  have hG' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne _ _ (by rw [hGB]; exact h0.1)
  have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne _ _ (by rw [hUB]; exact h0.2)
  refine Runs.ite (fun _ => ?_) (fun _ => ?_) <;>
  · refine Runs.bind (Runs.bind (Runs.ofOk (v := false)
      (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, hmte]) (Runs.pure ?_)))
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.ofOk (v := false) (by
        simp only [PreSail.readReg]; exact congrArg (fun b => EStateM.Result.ok b u) hspe) ?_)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
      Runs.frameOk (FrameOk.undefPMRS _) fun _ t2 f2 => ?_))
    refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
      Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
    have finish : Runs (do
        let memstatus ← PhysMemWrite ad n acc none (Sail.BitVec.castWidth v)
        if IsFault__2 memstatus then HandleExternalWriteAbort memstatus ad (n : Int) acc else
            pure ())
        t4 (fun _ t => Cut s va acc n (Sail.BitVec.castWidth v) dest t) := by
      obtain ⟨st, t5, write, hf2, _⟩ := physMemWrite_run ad n acc (Sail.BitVec.castWidth v)
        t4 (by rw [hG', Bool.and_false]) hU'
      refine Runs.bind ⟨st, t5, write, ?_⟩
      simp only [hf2, Bool.false_eq_true, ↓reduceIte]
      have same : t4.events = u.events := f4.2.2.1.trans
        (f3.2.2.1.trans (f2.2.2.1.trans f1.2.2.1))
      refine Runs.pure ⟨t4, ad, st, ?_, ?_, hva, hpa, write⟩
      · unfold EventsPrefix; rw [same]; exact quiet.1
      · unfold eventDelta; rw [same]; exact quiet.2
    cases pair
    · cases exclusive : acc.exclusive <;>
        simp only [notAtomic, Bool.or_false, Bool.false_or, Bool.true_or, Bool.false_eq_true,
          ↓reduceIte, Bool.not_false, Bool.not_true, pure_bind, ite_self] <;>
        exact finish
    · have ordered := permitted rfl
      cases exclusive : acc.exclusive <;>
        simp only [notAtomic, Bool.false_or, Bool.true_or, ordered, ↓reduceIte,
          Bool.not_true, Bool.false_eq_true, pure_bind, ite_self] <;>
        exact finish

theorem alignedCut {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {n : Nat}
    (pair hi : Bool) (v : BitVec (n * 8)) (I : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (notAtomic : acc.atomicop = false) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hal : isAligned va n = true) (hq : inQuantity16
        va n)
    (permitted : pair = true → (n = 8 ∨ n = 16) ∧ (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (hle : runVal (BigEndian acc.acctype) s = some false)
    (scope : TScope s) (dest : Nat)
    (hall : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ a g p, alt.outcome = .ok dest a g p ∧ (∀ i < n, isMMIO (dest + i) = false) ∧
        dest + n ≤ 2 ^ 56)
    (hv : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) :
    Runs (Mem_set__2 va n acc pair hi v) s
      (fun _ t => Cut s va acc n (BitVec.cast (by omega) v) dest t) := by
  have endian : BigEndian acc.acctype = BigEndian .AccessType_GPR := by
    rcases dataKind with kind | kind <;> rw [kind]
    rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [endian] at hle
    unfold runVal at hle
    rw [LdstKit.bigEndian_run s I.execEL0 I.aarch64 I.noA32 I.aa64el0] at hle
    exact Option.some.inj hle
  have ha : va.toNat % n = 0 := by simpa [isAligned] using hal
  have hA : IsAligned__1 va (if pair then (Int.toNatChecked ((n : Int).ediv 2) : Int) else n) = true
      := by
    cases hpair : pair
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact isAligned1_of va n (by omega) ha
    · simp only [↓reduceIte]
      rcases (permitted hpair).1 with rfl | rfl
      · exact isAligned1_of va 4 (by decide) (by omega)
      · exact isAligned1_of va 8 (by decide) (by omega)
  have hasimd : (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
      := hv
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hA, Bool.not_true, hasimd, pure_bind]
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l1 t1 f1 =>
    Runs.frameOk (FrameOk.undefConstraint _) fun _ t2 f2 => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun l3 t3 f3 =>
    Runs.frameOk (FrameOk.undefBool _) fun _ t4 f4 => ?_))
  have F4 := ((f1.trans f2).trans f3).trans f4
  obtain ⟨Dr, -, -, -, -, -, -⟩ := F4.trans (Frame.refl _)
  rw [endian]
  refine Runs.bind ⟨_, _, LdstKit.bigEndian_run t4 (by rw [Dr]; exact I.execEL0) (by
      rw [Dr]; exact I.aarch64)
    (by rw [Dr]; exact I.noA32) (by rw [Dr]; exact I.aa64el0), ?_⟩
  have hbe4 : LdstKit.bigEnd t4.regs = false := by rw [Dr]; exact hbe
  simp only [hbe4, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.pure ?_)
  have F5 := F4.trans (frame_bigEndState t4)
  obtain ⟨Er, Em, -, -, -, -, -⟩ := F5.trans (Frame.refl _)
  have I5 := inScope_same_regs_mem I Er Em
  have hmem5 : memOf (LdstKit.BigEnd.bigEndState t4) = memOf s := by unfold memOf; rw [Em]
  have hlse5 : featureAt (LdstKit.BigEnd.bigEndState t4).regs .FEAT_LSE2 = true := by
    rw [Er]; exact M.lse2
  have hmte5 : featureAt (LdstKit.BigEnd.bigEndState t4).regs .FEAT_MTE2 = false := by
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
    have hall5 : ∀ alt ∈ (translate c
        (memOf (LdstKit.BigEnd.bigEndState t4)) (accessOf acc true) va).alts,
        ∃ a g p, alt.outcome = .ok dest a g p ∧ (∀ i < n, isMMIO (dest + i) = false) ∧
          dest + n ≤ 2 ^
            56 := by
      rw [hmem5]; exact hall
    have scope5 : TScope (LdstKit.BigEnd.bigEndState t4) := by
      apply scope.ofRegs <;> rw [Er]
    refine (singleCut pair _ I5 dataKind notAtomic hlse5 hmte5 hn hq (fun h =>
      (permitted h).2) scope5 dest hall5).mono fun _ t cut => ?_
    rw [Sail.BitVec.castWidth_eq, castWidth_eq_cast (by omega)] at cut
    obtain ⟨u, ad, ret, pref, quiet, r⟩ := cut
    refine ⟨u, ad, ret, ?_, ?_, r⟩
    · unfold EventsPrefix at pref
      rwa [F5.2.2.1] at pref
    · unfold eventDelta at quiet
      rwa [F5.2.2.1] at quiet

end IsaWitness.ModelIface.Step.Export.UserStoreSteps
