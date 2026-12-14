/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Kit.Reads
public import IsaWitness.Forms.Sve.Table0
import IsaWitness.Forms.Sve.Data

set_option autoImplicit false
namespace IsaWitness.Forms.Table.SveV1.AccessGate
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Impl IsaWitness.Forms.Kit.Reads

private theorem cntd_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.Sve.Cntd.reads := list_sub_of_all rfl
private theorem cntd_feat : Loc.field RField.FeatureImpl ∈ Forms.Sve.Cntd.reads := by decide

open SimdAccess in
/-- Shared access gate. The continuation may read additional predicate or vector locations. -/
public theorem sveBody_reads {ls : List Loc} (b : Bool) (p : Prog)
    (incl : ∀ l ∈ Forms.Sve.Cntd.reads, l ∈ ls) (hfin : p.Reads ls) :
    (SimdAccess.testRegs Forms.Sve.Cntd.available
      (EodCases.eodW b (SveAccess.checkSVE p)) (EodCases.eodW b Forms.Sve.Cntd.undef)).Reads
        ls := by
  have hacc : ∀ l ∈ SimdAccess.accessReads, l ∈ ls :=
    by
      have sub : ∀ l ∈ SimdAccess.accessReads, l ∈ Forms.Sve.Cntd.reads := list_sub_of_all rfl
      exact fun l h => incl l (sub l h)
  have hbti : ∀ l ∈ BtiStep.btiReads, l ∈ ls := fun l h => incl l (cntd_bti l h)
  have pc : Loc.field RField._PC ∈ ls := incl _ (by decide)
  have hfeat : ∀ f r r', Agree ls r r' → featureAt r f = featureAt r' f :=
    fun f _ _ h => FeatureGate.feature_agree f h (incl _ cntd_feat)
  have hcheckEL3 : ∀ {p : Prog}, p.Reads ls →
      (SimdAccess.checkEL3 p).Reads ls := by
    intro p hp
    unfold SimdAccess.checkEL3
    exact SimdAccess.testRegs_reads (by simd_reads hacc)
      (SimdAccess.testRegs_reads (by simd_reads hacc) (.raise fun _ _ _ => rfl)
        (.call (fun _ _ _ => rfl) fun _ => .done)) hp
  have henter : ∀ ec code el, (SveAccess.enterTrap ec code el).Reads ls := by
    intro ec code el
    unfold SveAccess.enterTrap
    refine .choose fun _ => .choose fun _ => .choose fun _ => ?_
    refine .call (fun s s' h => ?_) fun _ => .done
    have hp := congrArg (fun q : Model.Regs => q._PC) (h (Loc.field RField._PC) pc)
    simp only [Loc.copy] at hp; rw [hp]
  have hroute : ∀ ec code target, (SveAccess.routeTrap ec code target).Reads ls
      := by
    intro ec code target
    unfold SveAccess.routeTrap
    split
    · refine SimdAccess.askEL2_reads hacc fun en => ?_
      cases en
      · exact henter _ _ _
      · exact SimdAccess.testRegs_reads (by simd_reads hacc) (henter _ _ _) (henter _ _ _)
    · exact henter _ _ _
  have hvt : ∀ stream target, (SveAccess.vectorTrap stream target).Reads ls := by
    intro stream target; unfold SveAccess.vectorTrap SveAccess.smeTrap SveAccess.sveTrap
    split <;> exact hroute _ _ _
  have hfp : ∀ el, (SimdAccess.fpTrap el).Reads ls :=
    fun el => .call (fun _ _ _ => rfl) fun _ => .done
  have hcheck : ∀ stream {p : Prog}, p.Reads ls →
      (SveAccess.checkVectorMode stream p).Reads ls := by
    intro stream p hp
    unfold SveAccess.checkVectorMode SveAccess.checkVectorEL2 SveAccess.checkVectorEL3
    refine .bump (SimdAccess.askHost_reads hacc fun host => ?_)
    have hel2 : (SimdAccess.askEL2 fun enabled =>
        let rest := SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r && VectorEnable.el3Blocked
            stream r)
          (if stream then SveAccess.vectorTrap true Model.EL3
           else SimdAccess.testRegs SimdAccess.el3TrapUndefined (.raise fun _ => .Error_Undefined
               ())
             (SveAccess.vectorTrap false Model.EL3))
          (if stream then SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r &&
              SimdAccess.el3TrapEnabled r)
             (SimdAccess.fpTrap Model.EL3) p
           else SimdAccess.checkEL3 p)
        if enabled then
          let fp := SimdAccess.testRegs SimdAccess.el2TrapUsesFpen
            (SimdAccess.testRegs SimdAccess.el2TrapFpenDisabled (SimdAccess.fpTrap Model.EL2) rest)
            (SimdAccess.testRegs SimdAccess.el2TrapTfp (SimdAccess.fpTrap Model.EL2) rest)
          SimdAccess.testRegs (VectorEnable.el2Blocked stream) (SveAccess.vectorTrap stream
              Model.EL2) fp
        else rest).Reads ls := by
      refine SimdAccess.askEL2_reads hacc fun enabled => ?_
      have hrest : (SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r && VectorEnable.el3Blocked
          stream r)
          (if stream then SveAccess.vectorTrap true Model.EL3
           else SimdAccess.testRegs SimdAccess.el3TrapUndefined (.raise fun _ => .Error_Undefined
               ())
             (SveAccess.vectorTrap false Model.EL3))
          (if stream then SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r &&
              SimdAccess.el3TrapEnabled r)
             (SimdAccess.fpTrap Model.EL3) p
           else SimdAccess.checkEL3 p)).Reads ls := by
        refine SimdAccess.testRegs_reads (by cases stream <;> unfold VectorEnable.el3Blocked <;>
            simd_reads hacc) ?_ ?_
        · cases stream
          · exact SimdAccess.testRegs_reads (by simd_reads hacc)
              (.raise fun _ _ _ => rfl) (hvt false Model.EL3)
          · exact hvt true Model.EL3
        · cases stream
          · exact hcheckEL3 hp
          · exact SimdAccess.testRegs_reads (c := fun r => SimdAccess.hasEL3 r &&
              SimdAccess.el3TrapEnabled r) (by simd_reads hacc) (hfp Model.EL3) hp
      cases enabled
      · exact hrest
      · exact SimdAccess.testRegs_reads
          (by cases stream <;> unfold VectorEnable.el2Blocked <;> (try simd_reads hacc) <;> rfl)
          (hvt stream Model.EL2)
          (SimdAccess.testRegs_reads (by simd_reads hacc)
            (SimdAccess.testRegs_reads (by simd_reads hacc) (hfp Model.EL2) hrest)
            (SimdAccess.testRegs_reads (by simd_reads hacc) (hfp Model.EL2) hrest))
    cases host
    · exact SimdAccess.testRegs_reads
        (by cases stream <;> unfold VectorEnable.el1Blocked <;> simd_reads hacc)
        (hvt stream Model.EL1)
        (SimdAccess.testRegs_reads (by simd_reads hacc) (hfp Model.EL1) hel2)
    · exact hel2
  refine SimdAccess.testRegs_reads (fun r r' h => by
    unfold Forms.Sve.Cntd.available
    rw [hfeat .FEAT_SVE r r' h, hfeat .FEAT_SME r r' h])
    (EodCases.eodW_reads hbti b ?_)
    (EodCases.eodW_reads hbti b (.raise fun _ _ _ => rfl))
  unfold SveAccess.checkSVE
  exact SimdAccess.testRegs_reads (by simd_reads hacc)
    (hcheck true hfin)
    (SimdAccess.testRegs_reads (fun r r' h => by
      rw [hfeat .FEAT_SME r r' h, hfeat .FEAT_SVE r r' h])
      (hcheck true (hroute _ _ _)) (hcheck false hfin))

open SimdAccess in
public theorem sveCount_reads (rd : BitVec 5) (value : Model.Regs → BitVec 64)
    (respects : ∀ r r', SimdLength.lengthAt r = SimdLength.lengthAt r' → value r = value r') :
    (let result := GprResult.prog [1743] rd value
     SimdAccess.testRegs SimdAccess.streaming
       (SimdLength.lengthSetup true result) (SimdLength.lengthSetup false result)).Reads
         Forms.Sve.Cntd.reads := by
  have hacc : ∀ l ∈ SimdAccess.accessReads, l ∈ Forms.Sve.Cntd.reads := list_sub_of_all rfl
  have hlen : ∀ l ∈ SimdReg.lengthReads, l ∈ Forms.Sve.Cntd.reads := list_sub_of_all rfl
  have hres : (GprResult.prog [1743] rd value).Reads Forms.Sve.Cntd.reads := by
    unfold GprResult.prog
    refine BtiStep.bumps_reads _ _ (.setRegs (fun _ _ r r' _ hr l hl => ?_) .done)
    have hlen_eq : SimdLength.lengthAt r = SimdLength.lengthAt r' :=
      SimdReg.lengthAt_reads hacc hlen r r' hr
    have hval : value r = value r' := respects r r' hlen_eq
    rw [hval]
    unfold GprResult.footprint at hl
    split at hl
    · rename_i hrange
      have hne : rd.toNat ≠ 31 := by omega
      simp only [List.mem_singleton] at hl
      subst l
      simp [Forms.AddSubShift.writeX64, hne, Loc.copy, Forms.AddSubShift.set_after]
    · simp at hl
  exact SimdAccess.testRegs_reads (by simd_reads hacc)
    (SimdReg.lengthSetup_reads hacc true hres)
    (SimdReg.lengthSetup_reads hacc false hres)

end IsaWitness.Forms.Table.SveV1.AccessGate
