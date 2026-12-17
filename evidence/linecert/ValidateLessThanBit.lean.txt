import IsaWitness.Release.Export.LineCert
import CertiFFI.Generic.Card.LessThanBit.Progress
import CertiFFI.Generic.Card.LessThanBit.Rebuild
/-! Validation: lessThanBit's per-index bundle is LineCert's at its words / Site / track = run. -/
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Generic.Card.LessThanBit
set_option linter.unusedSectionVars false
namespace V
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

theorem startX_eq (k : Nat) (u : State) :
    CertiFFI.Generic.Card.LessThanBit.StartX (real := real) inv k u ↔
      IsaWitness.Release.Export.LineCert.StartX (real := real) inv words k u := Iff.rfl

theorem ready_eq (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (u : State) :
    CertiFFI.Generic.Card.LessThanBit.Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 k u ↔
      IsaWitness.Release.Export.LineCert.Ready I hI (real := real) inv words
        (Site a0 a1 a2 a3 b0 b1 b2 b3) k u := Iff.rfl

theorem inv_eq (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (s : State) :
    CertiFFI.Generic.Card.LessThanBit.Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ↔
      IsaWitness.Release.Export.LineCert.Inv I hI (real := real) inv words
        (Site a0 a1 a2 a3 b0 b1 b2 b3) (fun k g => track g = run a0 a1 a2 a3 b0 b1 b2 b3 g0 k)
        k s := Iff.rfl

theorem site_reg_eq (w : BitVec 32) (u : State) :
    (∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false) ↔
    IsaWitness.Release.Export.LineCert.siteReg w u := Iff.rfl

theorem ldpView_eq (va lo hi : BitVec 64) (u : State) :
    LdpView va lo hi u ↔ IsaWitness.Release.Export.LineCert.LdpView va lo hi u := Iff.rfl

variable [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]

/-- lessThanBit's progress statement from LineCert.progress, the arms from the card's own
`Progress` (here via the card's theorem at each index: harm/hnr are exactly what it dispatches). -/
theorem progress_via_linecert (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (base ret : BitVec 64)
    (Fin : State → Prop) (hout : ¬ InLine base 35 ret)
    (harm : ∀ k, k < 35 → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc →
      Site a0 a1 a2 a3 b0 b1 b2 b3 k u → FormRunOkAt real inv u (words k))
    (hnr : ∀ k, k < 35 → NonRaiserWord (words k) = true) :
    StepProgG (UserCycle real inv)
      (LineI base 35 ret (CertiFFI.Generic.Card.LessThanBit.Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0) Fin)
      (InLine base 35) (fun s => QuietPend s.regs) :=
  IsaWitness.Release.Export.LineCert.progress I hI inv words 35 (Site a0 a1 a2 a3 b0 b1 b2 b3)
    (fun k g => track g = run a0 a1 a2 a3 b0 b1 b2 b3 g0 k) base ret Fin hout harm hnr

end V
