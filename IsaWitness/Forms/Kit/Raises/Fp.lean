module
public import IsaWitness.Forms.Kit.Raises.Rules
public import IsaWitness.Forms.Kit.Raises.Data
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe

/-!
# Raise kinds of lowered FP effect trees (D685/D686)

`m.lower k` raises within `rs` when every raise of `m` is `Error_Undefined` (`SafeRaises`, the
DecodeEL0 FP library's rs-free property) and `undefined ∈ rs`. Port of v10
`Cycle.Proof.S3RaisesMore.rk_lower` / `rk_processException`, over any `rs`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp
public section
open IsaWitness.Forms.Kit.Raises.Rules IsaWitness.Forms.Kit.Raises.Fp.Safety

variable {rs : List RaiseKind}

theorem processException (except : FPExc) (fpcr : BitVec 64) {k : Prog} (h : k.Raises rs) :
    (Forms.ScalarFP.processException except fpcr k).Raises rs := by
  have takeR (el : BitVec 2) (rec : ExceptionRecord) : (Forms.ScalarFP.take el rec).Raises rs :=
    .call (fun _ => .done)
  have enterR (rec : ExceptionRecord) : (Forms.ScalarFP.enter rec).Raises rs := by
    apply askEL2
    intro enabled
    cases enabled
    · exact takeR _ _
    · exact .test (takeR _ _) (takeR _ _)
  have trap (acc : BitVec 8) : (Forms.ScalarFP.trapProgram acc).Raises rs :=
    .choose (fun _ => .choose (fun _ => .choose (fun _ => .choose (fun _ => enterR _))))
  have signal : (Forms.ScalarFP.takeFP except).Raises rs := .choose (fun _ => .bump (trap _))
  have sticky : (Forms.ScalarFP.setFlag except k).Raises rs := .setRegs h
  apply Prog.Raises.bump
  unfold Forms.ScalarFP.exceptionGate
  cases Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine .test (askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

theorem lower (hU : UndefOK rs) {α : Type} {m : Forms.ScalarFP.Effects α} {k : α → Prog}
    (hm : SafeRaises m) (tail : ∀ a, (k a).Raises rs) : (m.lower k).Raises rs := by
  induction m with
  | pure a => exact tail a
  | alternate next ih =>
    simp only [SafeRaises] at hm
    exact .peek fun b => ih b (hm b)
  | query control next ih =>
    simp only [SafeRaises] at hm
    cases control
    · exact ih false (hm false)
    · exact .peek fun b => ih b (hm b)
    · exact askFullA64 fun b => ih b (hm b)
  | ufc next ih =>
    simp only [SafeRaises] at hm
    exact .setRegs (ih hm)
  | tinyRound fpexc next ih =>
    simp only [SafeRaises] at hm
    cases fpexc
    · exact ih hm
    · exact .setRegs (ih hm)
  | bump site next ih =>
    simp only [SafeRaises] at hm
    exact .bump (ih hm)
  | choose site generator h recorded next ih =>
    simp only [SafeRaises] at hm
    exact .choose fun a => ih a (hm a)
  | fpException except fpcr next ih =>
    simp only [SafeRaises] at hm
    exact processException except fpcr (ih hm)
  | raise e =>
    simp only [SafeRaises] at hm
    subst hm
    exact .raise fun _ => hU

end
end IsaWitness.Forms.Kit.Raises.Fp
