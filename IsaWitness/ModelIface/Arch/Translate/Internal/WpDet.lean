module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpProj
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

set_option maxRecDepth 100000

/-- A query whose two runs agree returns, from any state with `s0`'s registers, the value `cfgAt`
  saw. -/
theorem EvalTo.ofDetH {α : Type} {m : SailM α} {s0 s : State} {v : α} (h : DetH m m s0 (fun a b =>
    a = b))
    (hv : runVal m s = some v) (hs : s.regs = s0.regs) : EvalTo m s0 v := fun t ht => by
  obtain ⟨w, u, h1, g, hw⟩ := DetH.runVal (p := id) h hv hs t ht
  simp only [id] at hw
  subst hw
  exact ⟨u, h1, g⟩

theorem haveS1TG_det (tg : TGx) (s0 : State) :
    DetH (AArch64_HaveS1TG tg) (AArch64_HaveS1TG tg) s0 (fun a b => a = b) := by
  cases tg <;> (unfold AArch64_HaveS1TG; det_tac)

theorem el2Enabled_det (s0 : State) : DetH (EL2Enabled ()) (EL2Enabled ()) s0 (fun a b => a = b) :=
    by
  unfold EL2Enabled; det_tac

theorem access55 (va : BitVec 64) : BitVec.access va 55 = BitVec.ofBool (va.getLsbD 55) := by
  unfold BitVec.access; congr 1

theorem getVARange_lower (va : BitVec 64) :
    (AArch64_GetVARange va == VARange.VARange_LOWER) = !va.getLsbD 55 := by
  unfold AArch64_GetVARange
  rw [access55]
  generalize va.getLsbD 55 = b
  cases b <;> rfl

-- D855: v10 `wp_det` (the walk parameters agree, from the WpEL10/20 Lo/Hi determinism
-- lemmas) is not here: WpEL x4 are over the 60 s module cap as written and are being split;
-- it lands with them.

end IsaWitness.Std.Translate.Proof
