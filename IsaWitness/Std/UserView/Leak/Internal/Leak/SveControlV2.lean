/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.PublicControlProgV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSpecialControl
import all IsaWitness.Std.Kit.SveAccess.Reads
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSpecialControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.Leak.SvePublicV2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SveAccess SveCount
open IsaWitness.Std.Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

private theorem privateControl.bump {site : Nat} {k : Prog} (hk : PublicControlProgV2 k) :
    PublicControlProgV2 (.bump site k) := hk

private theorem privateControl.test {c : State → Bool} {t e : Prog}
    (hc : ∀ s1 s2, UserContentRegsEqV2 s1.regs s2.regs → c s1 = c s2)
    (ht : PublicControlProgV2 t) (he : PublicControlProgV2 e) :
    PublicControlProgV2 (.test c t e) :=
  ⟨hc, ht, he⟩

private theorem privateControl.call {α : Type} {c : State → Call α} {k : α → Prog} :
    PublicControlProgV2 (.call c k) := trivial

private theorem privateControl.raise {e : State → exception} :
    PublicControlProgV2 (.raise e) := trivial


private theorem bumps (ks : List Nat) (p : Prog) (hp : PublicControlProgV2 p) :
    PublicControlProgV2 (BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons _ _ ih => exact privateControl.bump ih

theorem testAccess_public {condition : Regs → Bool} {yes no : Prog}
    (reads : ReadsRegs accessReads condition)
    (hy : PublicControlProgV2 yes) (hn : PublicControlProgV2 no) :
    PublicControlProgV2 (testRegs condition yes no) :=
  privateControl.test (fun _ _ same => reads _ _ (accessRegs_agree same.1)) hy hn

private theorem askEL2_public {k : Bool → Prog} (hk : ∀ b, PublicControlProgV2 (k b)) :
    PublicControlProgV2 (askEL2 k) := by
  unfold askEL2
  repeat' first
  | exact hk _
  | apply testAccess_public
  | apply privateControl.bump
  | exact bumps _ _ (testAccess_public (by simd_reads fun _ h => h) (hk true) (hk false))
  | simd_reads fun _ h => h

private theorem askHost_public {k : Bool → Prog} (hk : ∀ b, PublicControlProgV2 (k b)) :
    PublicControlProgV2 (askHost k) := by
  have inner : PublicControlProgV2 (askEL2 fun enabled =>
      if enabled then testRegs hostBits (k true) (k false) else k false) := by
    apply askEL2_public
    intro enabled
    cases enabled
    · exact hk false
    · exact testAccess_public (by simd_reads fun _ h => h) (hk true) (hk false)
  unfold askHost
  exact testAccess_public (by simd_reads fun _ h => h)
    (testAccess_public (by simd_reads fun _ h => h)
      (privateControl.bump (bumps _ _ inner)) (bumps _ _ inner))
    (hk false)

private theorem lengthSetup_public (stream : Bool) {p : Prog} (hp : PublicControlProgV2 p) :
    PublicControlProgV2 (SimdLength.lengthSetup stream p) := by
  unfold SimdLength.lengthSetup
  apply privateControl.bump
  apply askHost_public
  intro _
  apply askHost_public
  intro host
  cases host
  · exact askEL2_public fun _ => hp
  · exact hp


theorem chooseBits_public {width site : Nat} {k : BitVec width → Prog}
    (hk : ∀ b, PublicControlProgV2 (k b)) :
    PublicControlProgV2 (.choose site (.bits width) k) :=
  ⟨(IsaWitness.Std.Leak.chooseBits_public (width := width) (site := site)
      (k := fun _ => .done) (fun _ => trivial)).1, hk⟩

private theorem enterSveTrap_public (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    PublicControlProgV2 (enterTrap kind code target) := by
  unfold enterTrap
  refine ⟨?_, fun _ => ⟨?_, fun _ => chooseBits_public fun _ => privateControl.call⟩⟩ <;>
    intro label a b v w same left right <;>
    cases a <;> cases b <;> cases same <;>
    change EStateM.Result.ok _ _ = EStateM.Result.ok v _ at left <;>
    change EStateM.Result.ok _ _ = EStateM.Result.ok w _ at right <;>
    exact (EStateM.Result.ok.inj left).1.symm.trans (EStateM.Result.ok.inj right).1

private theorem routeSveTrap_public (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    PublicControlProgV2 (routeTrap kind code target) := by
  unfold routeTrap
  split
  · apply askEL2_public
    intro enabled
    cases enabled
    · exact enterSveTrap_public _ _ _
    · exact testAccess_public (by simd_reads fun _ h => h) (enterSveTrap_public _ _ _) (enterSveTrap_public _ _ _)
  · exact enterSveTrap_public _ _ _

private theorem vectorTrap_public (stream : Bool) (target : BitVec 2) :
    PublicControlProgV2 (vectorTrap stream target) := by
  cases stream <;> exact routeSveTrap_public _ _ _

private theorem checkVectorEL3_public (stream : Bool) {next : Prog} (h : PublicControlProgV2 next) :
    PublicControlProgV2 (checkVectorEL3 stream next) := by
  unfold checkVectorEL3
  apply testAccess_public (el3Blocked_reads (fun _ h => h) stream)
  · cases stream
    · simp only [Bool.false_eq_true, ite_false]
      exact testAccess_public (by simd_reads fun _ h => h) privateControl.raise (vectorTrap_public _ _)
    · exact vectorTrap_public true EL3
  · cases stream
    · unfold checkEL3
      exact testAccess_public (condition := fun r => hasEL3 r && el3TrapEnabled r)
        (by simd_reads fun _ h => h)
        (testAccess_public (condition := el3TrapUndefined) (by simd_reads fun _ h => h)
          privateControl.raise privateControl.call) h
    · exact testAccess_public (condition := fun r => hasEL3 r && el3TrapEnabled r)
        (by simd_reads fun _ h => h) privateControl.call h


private theorem checkVectorEL2_public (stream : Bool) {next : Prog} (h : PublicControlProgV2 next) :
    PublicControlProgV2 (checkVectorEL2 stream next) := by
  have tail := checkVectorEL3_public stream h
  unfold checkVectorEL2
  apply askEL2_public
  intro enabled
  cases enabled
  · exact tail
  · exact testAccess_public (el2Blocked_reads (fun _ h => h) stream) (vectorTrap_public _ _)
      (testAccess_public (by simd_reads fun _ h => h)
        (testAccess_public (by simd_reads fun _ h => h) privateControl.call tail)
        (testAccess_public (by simd_reads fun _ h => h) privateControl.call tail))

private theorem checkVectorMode_public (stream : Bool) {next : Prog} (h : PublicControlProgV2 next) :
    PublicControlProgV2 (checkVectorMode stream next) := by
  have tail := checkVectorEL2_public stream h
  unfold checkVectorMode
  apply privateControl.bump
  apply askHost_public
  intro host
  cases host
  · exact testAccess_public (el1Blocked_reads (fun _ h => h) stream) (vectorTrap_public _ _)
      (testAccess_public (by simd_reads fun _ h => h) privateControl.call tail)
  · exact tail

theorem checkSVE_public {next : Prog} (h : PublicControlProgV2 next) : PublicControlProgV2 (checkSVE next) := by
  unfold checkSVE
  exact testAccess_public (by simd_reads fun _ h => h) (checkVectorMode_public true h)
    (testAccess_public (by simd_reads fun _ h => h)
      (checkVectorMode_public true (routeSveTrap_public _ _ _)) (checkVectorMode_public false h))


theorem lengthPublic {p : Prog} (hp : PublicControlProgV2 p) :
    PublicControlProgV2 (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  testAccess_public (by simd_reads fun _ h => h)
    (lengthSetup_public true hp) (lengthSetup_public false hp)

theorem eod (bti : Bool) {p : Prog} (h : PublicControlProgV2 p) :
    PublicControlProgV2 (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact privateControl.test (fun a b hab => btiFault_eq_of_userContentRegsEq a b hab.1)
      privateControl.call h

end IsaWitness.Std.Leak.SvePublicV2
end
