/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
public import IsaWitness.Std.Kit.VectorResult
public import IsaWitness.Std.Forms.VectorArithmetic.PairSpec
public import IsaWitness.Std.Forms.VectorTransfer.MoveProgram
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Base.Schema

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
open SimdAccess Regime

namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem accessRegs_agree {r1 r2 : Regs} (same : UserContentRegsEq r1 r2) :
    Agree accessReads r1 r2 := by
  intro l found
  simp only [accessReads, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [same] <;>
    simp (config := {decide := true}) only [Loc.copy, userContentOf, Register.TPIDR_EL0,
      Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2, Regs.ref_BitVec_64,
      regmap_set_self]
  all_goals first | rfl | congr 1 <;> apply regmap_set_self

private theorem testAccess_public {condition : Regs → Bool} {yes no : Prog}
    (reads : ReadsRegs accessReads condition)
    (hy : PublicControlProg yes) (hn : PublicControlProg no) :
    PublicControlProg (testRegs condition yes no) :=
  PublicControlProg.test (fun _ _ same => reads _ _ (accessRegs_agree same)) hy hn

private theorem askEL2_public {k : Bool → Prog} (hk : ∀ b, PublicControlProg (k b)) :
    PublicControlProg (askEL2 k) := by
  unfold askEL2
  repeat' first
  | exact hk _
  | apply testAccess_public
  | apply PublicControlProg.bump
  | exact bumps_publicControlProg _ _ (testAccess_public (by simd_reads fun _ h => h) (hk true) (hk false))
  | simd_reads fun _ h => h

private theorem askHost_public {k : Bool → Prog} (hk : ∀ b, PublicControlProg (k b)) :
    PublicControlProg (askHost k) := by
  have inner : PublicControlProg (askEL2 fun enabled =>
      if enabled then testRegs hostBits (k true) (k false) else k false) := by
    apply askEL2_public
    intro enabled
    cases enabled
    · exact hk false
    · exact testAccess_public (by simd_reads fun _ h => h) (hk true) (hk false)
  unfold askHost
  exact testAccess_public (by simd_reads fun _ h => h)
    (testAccess_public (by simd_reads fun _ h => h)
      (PublicControlProg.bump (bumps_publicControlProg _ _ inner)) (bumps_publicControlProg _ _ inner))
    (hk false)

theorem checkFpen_public {p : Prog} (hp : PublicControlProg p) :
    PublicControlProg (checkFpen p) := by
  have third : PublicControlProg (checkEL3 p) :=
    testAccess_public (by simd_reads fun _ h => h)
      (testAccess_public (by simd_reads fun _ h => h) PublicControlProg.raise PublicControlProg.call) hp
  have cptr : PublicControlProg (checkCptr p) := by
    unfold checkCptr
    apply askEL2_public
    intro enabled
    cases enabled
    · exact third
    · exact testAccess_public (by simd_reads fun _ h => h)
        (PublicControlProg.bump (testAccess_public (by simd_reads fun _ h => h) PublicControlProg.call third))
        (testAccess_public (by simd_reads fun _ h => h) PublicControlProg.call third)
  unfold checkFpen
  apply askHost_public
  intro host
  cases host
  · exact PublicControlProg.bump (testAccess_public (by simd_reads fun _ h => h) PublicControlProg.call cptr)
  · exact cptr

private theorem askFullA64_public {k : Bool → Prog} (hk : ∀ b, PublicControlProg (k b)) :
    PublicControlProg (askFullA64 k) := by
  have third : PublicControlProg (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) :=
    testAccess_public (by simd_reads fun _ h => h) (hk true) (hk false)
  have second : PublicControlProg (askEL2 fun enabled =>
      if enabled then testRegs fullA64El2 (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) (k false)
      else testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)) := by
    apply askEL2_public
    intro enabled
    cases enabled
    · exact third
    · exact testAccess_public (by simd_reads fun _ h => h) third (hk false)
  unfold askFullA64
  apply testAccess_public (by simd_reads fun _ h => h) _ (hk false)
  apply askHost_public
  intro host
  cases host
  · exact testAccess_public (by simd_reads fun _ h => h) second (hk false)
  · exact second

theorem chooseBool_public {site : Nat} {k : Bool → Prog}
    (hk : ∀ b, PublicControlProg (k b)) :
    PublicControlProg (.choose site .bool k) := by
  refine ⟨?_, hk⟩
  intro label a b v w same left right
  change EStateM.Result.ok (a.choiceState.1 label .bool) a = .ok v a at left
  change EStateM.Result.ok (b.choiceState.1 label .bool) b = .ok w b at right
  rw [same] at left
  exact (EStateM.Result.ok.inj left).1.symm.trans (EStateM.Result.ok.inj right).1

theorem chooseBits_public {width site : Nat} {k : BitVec width → Prog}
    (hk : ∀ b, PublicControlProg (k b)) :
    PublicControlProg (.choose site (.bits width) k) := by
  refine ⟨?_, hk⟩
  intro label a b v w same left right
  change EStateM.Result.ok (a.choiceState.1 label (.bitvector width)) a = .ok v a at left
  change EStateM.Result.ok (b.choiceState.1 label (.bitvector width)) b = .ok w b at right
  rw [same] at left
  exact (EStateM.Result.ok.inj left).1.symm.trans (EStateM.Result.ok.inj right).1

private theorem enterStreamingTrap_public (el : BitVec 2) :
    PublicControlProg (enterStreamingTrap el) := by
  unfold enterStreamingTrap
  refine ⟨?_, fun _ => ⟨?_, fun _ => chooseBits_public fun _ => PublicControlProg.call⟩⟩
  · intro label a b v w same left right
    cases a
    cases b
    cases same
    change EStateM.Result.ok _ _ = EStateM.Result.ok v _ at left
    change EStateM.Result.ok _ _ = EStateM.Result.ok w _ at right
    exact (EStateM.Result.ok.inj left).1.symm.trans (EStateM.Result.ok.inj right).1
  · intro label a b v w same left right
    cases a
    cases b
    cases same
    change EStateM.Result.ok _ _ = EStateM.Result.ok v _ at left
    change EStateM.Result.ok _ _ = EStateM.Result.ok w _ at right
    exact (EStateM.Result.ok.inj left).1.symm.trans (EStateM.Result.ok.inj right).1

theorem checkAdvSimd_public {p : Prog} (hp : PublicControlProg p) :
    PublicControlProg (checkAdvSimd p) := by
  have trap : PublicControlProg streamingTrap := by
    unfold streamingTrap
    apply askEL2_public
    intro active
    cases active
    · exact enterStreamingTrap_public 1#2
    · exact testAccess_public (by simd_reads fun _ h => h)
        (enterStreamingTrap_public 2#2) (enterStreamingTrap_public 1#2)
  unfold checkAdvSimd checkStreaming
  apply checkFpen_public
  apply testAccess_public (by simd_reads fun _ h => h) _ hp
  apply askFullA64_public
  intro full
  cases full
  · exact trap
  · exact hp


private theorem vectorModeAgree {r1 r2 : Regs} (same : UserContentRegsEq r1 r2) :
    Agree (accessReads ++ VectorEnable.stateReads) r1 r2 := by
  intro l found
  rcases List.mem_append.mp found with access | mode
  · exact accessRegs_agree same l access
  · simp only [VectorEnable.stateReads, List.mem_singleton] at mode
    subst l
    rw [same]
    rfl

private theorem askEL0Mode_public {k : Bool → Prog} (hk : ∀ b, PublicControlProg (k b)) :
    PublicControlProg (VectorEnable.askEL0Mode k) := by
  have readMode := VectorEnable.el0A32_reads (ls := accessReads ++ VectorEnable.stateReads)
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
  have mode : PublicControlProg (testRegs VectorEnable.el0A32 (k true) (k false)) :=
    PublicControlProg.test (fun _ _ same => readMode _ _ (vectorModeAgree same)) (hk true) (hk false)
  have certain : PublicControlProg (testRegs (fun r => featureAt r .FEAT_AA32EL0)
      (.bump 8 (testRegs VectorEnable.el0A32 (k true) (k false))) (k false)) :=
    testAccess_public (by simd_reads fun _ h => h) (PublicControlProg.bump mode) (hk false)
  unfold VectorEnable.askEL0Mode
  exact testAccess_public (by simd_reads fun _ h => h)
    (PublicControlProg.bump (bumps_publicControlProg _ _ certain)) (bumps_publicControlProg _ _ certain)

private theorem queryMode_public (stream : Bool) {k : Bool → Prog}
    (hk : ∀ b, PublicControlProg (k b)) :
    PublicControlProg (VectorEnable.queryMode stream k) := by
  have read1 : ReadsRegs accessReads (VectorEnable.el1Blocked stream) := by
    intro r r' agree
    unfold VectorEnable.el1Blocked
    rw [show Register.CPACR_EL1.get r = Register.CPACR_EL1.get r' from
      agree_b64 agree .CPACR_EL1 (by decide)]
  have uses : ReadsRegs accessReads el2TrapUsesFpen := by simd_reads fun _ h => h
  have read2 : ReadsRegs accessReads (VectorEnable.el2Blocked stream) := by
    intro r r' agree
    unfold VectorEnable.el2Blocked
    rw [uses _ _ agree,
      show Register.CPTR_EL2.get r = Register.CPTR_EL2.get r' from agree_b64 agree .CPTR_EL2 (by decide),
      show Register.HCR_EL2.get r = Register.HCR_EL2.get r' from agree_b64 agree .HCR_EL2 (by decide)]
  have el3 : ReadsRegs accessReads hasEL3 := by simd_reads fun _ h => h
  have read3 : ReadsRegs accessReads (fun r => hasEL3 r && VectorEnable.el3Blocked stream r) := by
    intro r r' agree
    simp only [VectorEnable.el3Blocked, el3 _ _ agree,
      show Register.CPTR_EL3.get r = Register.CPTR_EL3.get r' from agree_b64 agree .CPTR_EL3 (by decide)]
  let third := testRegs (fun r => hasEL3 r && VectorEnable.el3Blocked stream r) (k false) (k true)
  have hthird : PublicControlProg third := testAccess_public read3 (hk false) (hk true)
  let second := askEL2 fun active =>
    if active then testRegs (VectorEnable.el2Blocked stream) (k false) third else third
  have hsecond : PublicControlProg second := by
    apply askEL2_public
    intro active
    cases active
    · exact hthird
    · exact testAccess_public read2 (hk false) hthird
  unfold VectorEnable.queryMode
  apply PublicControlProg.bump
  apply askEL0Mode_public
  intro aarch32
  cases aarch32
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply askHost_public
    intro host
    cases host
    · exact testAccess_public read1 (hk false) hsecond
    · exact hsecond
  · exact hk false

private theorem askEnabled_public {k : Bool → Prog} (hk : ∀ b, PublicControlProg (k b)) :
    PublicControlProg (VectorEnable.askEnabled k) := by
  unfold VectorEnable.askEnabled
  exact testAccess_public (by simd_reads fun _ h => h) (queryMode_public true hk)
    (testAccess_public (by simd_reads fun _ h => h) (queryMode_public false hk) (hk false))

private theorem lengthSetup_public (stream : Bool) {p : Prog} (hp : PublicControlProg p) :
    PublicControlProg (SimdLength.lengthSetup stream p) := by
  unfold SimdLength.lengthSetup
  apply PublicControlProg.bump
  apply askHost_public
  intro _
  apply askHost_public
  intro host
  cases host
  · exact askEL2_public fun _ => hp
  · exact hp

theorem storeVector_public {width : Nat} (dst : Fin 32) (value : State → BitVec width)
    (length : Regs → Int) :
    PublicControlProg (SimdReg.storeWith dst value length) := by
  unfold SimdReg.storeWith
  apply chooseBool_public
  intro _
  apply PublicControlProg.setRegs_footprint _ PublicControlProg.done
  intro l found
  simp only [List.mem_singleton] at found
  subst l
  exact isUserContentFootprintLoc_z dst

theorem writeVector_public {width : Nat} (dst : Fin 32) (value : Regs → BitVec width) :
    PublicControlProg (SimdReg.writeV dst value) := by
  unfold SimdReg.writeV
  have store : ∀ b : Bool, PublicControlProg
      (SimdReg.storeWith dst (fun s => value s.regs) (fun r => if b then SimdLength.lengthAt r else 128)) :=
    fun _ => storeVector_public _ _ _
  have enabled := askEnabled_public store
  exact testAccess_public (by simd_reads fun _ h => h) (lengthSetup_public true enabled)
    (lengthSetup_public false enabled)

theorem vectorResult_public {width : Nat} (sites : List Nat) (dst : Fin 32) (value : Regs → BitVec width) :
    PublicControlProg (VectorResult.prog sites dst value) :=
  checkAdvSimd_public (bumps_publicControlProg _ _ (writeVector_public _ _))


theorem pairVector_public {F : Type} {wide : F → Bool}
    (selected : (x : F) → Option (Forms.VectorPermute.Layout (wide x)))
    (dst : F → Fin 32) (width : (x : F) → Forms.VectorPermute.Layout (wide x) → Nat)
    (sites : (x : F) → Forms.VectorPermute.Layout (wide x) → List Nat)
    (value : (x : F) → (l : Forms.VectorPermute.Layout (wide x)) → Regs → BitVec (width x l))
    (reads : ∀ x l, ReadsRegs VectorResult.reads (value x l)) (x : F) :
    PublicControlProg ((Forms.VectorArithmetic.PairSpec.exec selected dst width sites value reads).prog x) := by
  unfold Forms.VectorArithmetic.PairSpec.exec
  dsimp only
  split
  · exact PublicControlProg.raise
  · exact vectorResult_public _ _ _

theorem moveVectorToGpr_public (lane : Nat) (dst : BitVec 5) (value : Regs → BitVec 64) :
    PublicControlProg (Forms.VectorTransfer.moveProg lane dst value) := by
  unfold Forms.VectorTransfer.moveProg
  split
  · exact checkFpen_public (gprResult_prog_publicControlProg _ _ _)
  · exact checkAdvSimd_public (gprResult_prog_publicControlProg _ _ _)

end IsaWitness.Std.Leak
end
