/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.SpecializationV1
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Translate.Internal.Run

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Run
set_option autoImplicit false

theorem refl :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : IsaWitness.Std.State),
      IsaWitness.Std.Translate.Proof.Frame s s :=
  @_root_.IsaWitness.Std.Translate.Proof.Frame.refl

theorem trans :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {s t u : IsaWitness.Std.State},
      IsaWitness.Std.Translate.Proof.Frame s t →
        IsaWitness.Std.Translate.Proof.Frame t u → IsaWitness.Std.Translate.Proof.Frame s u :=
  @_root_.IsaWitness.Std.Translate.Proof.Frame.trans

theorem assert :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {c : Bool} {msg : String}
      {s : IsaWitness.Std.State} {P : Unit → IsaWitness.Std.State → Prop},
      Eq.{1} c Bool.true →
        P Unit.unit s → IsaWitness.Std.Translate.Proof.Runs (ArmFull.assert c msg) s P :=
  @_root_.IsaWitness.Std.Translate.Proof.Runs.assert

theorem bind :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {α β : Type} {x : ArmFull.SailM α}
      {f : α → ArmFull.SailM β} {s : IsaWitness.Std.State} {P : β → IsaWitness.Std.State → Prop},
      (IsaWitness.Std.Translate.Proof.Runs x s fun (a : α) (t : IsaWitness.Std.State) =>
          IsaWitness.Std.Translate.Proof.Runs (f a) t P) →
        IsaWitness.Std.Translate.Proof.Runs (Bind.bind.{0, 0} x f) s P :=
  @_root_.IsaWitness.Std.Translate.Proof.Runs.bind

theorem frameOk :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {α : Type} {m : ArmFull.SailM α},
      IsaWitness.Std.Translate.Proof.FrameOk m →
        ∀ {s : IsaWitness.Std.State} {P : α → IsaWitness.Std.State → Prop},
          (∀ (v : α) (t : IsaWitness.Std.State),
              IsaWitness.Std.Translate.Proof.Frame s t → P v t) →
            IsaWitness.Std.Translate.Proof.Runs m s P :=
  @_root_.IsaWitness.Std.Translate.Proof.Runs.frameOk

theorem mono :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {α : Type} {m : ArmFull.SailM α}
      {s : IsaWitness.Std.State} {P Q : α → IsaWitness.Std.State → Prop},
      IsaWitness.Std.Translate.Proof.Runs m s P →
        (∀ (v : α) (t : IsaWitness.Std.State), P v t → Q v t) →
          IsaWitness.Std.Translate.Proof.Runs m s Q :=
  @_root_.IsaWitness.Std.Translate.Proof.Runs.mono

theorem pure :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {α : Type} {v : α}
      {s : IsaWitness.Std.State} {P : α → IsaWitness.Std.State → Prop},
      P v s → IsaWitness.Std.Translate.Proof.Runs (Pure.pure.{0, 0} v) s P :=
  @_root_.IsaWitness.Std.Translate.Proof.Runs.pure

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Run
