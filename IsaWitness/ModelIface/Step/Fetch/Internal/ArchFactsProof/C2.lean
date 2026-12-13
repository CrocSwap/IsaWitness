/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims

/-!
# C2: translation stability

The configuration is register-local (C2a, `cfgAtControlLocal`), and a translation depends on memory
    only through
the descriptors it reads (`Translate.readSetLocal`). With the table bytes of `va`'s walk agreeing,
    every EL0
translation of `va` and the three EL0 views follow.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.Translate

@[expose] public section

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- **C2** (translation stability). -/
theorem translationStable : TranslationStable := by
  intro s s' va hregs htab
  have hc : cfgAt s' va = cfgAt s va := cfgAtControlLocal s s' va hregs
  have ht : ∀ (c : Cfg) (acc : Access), cfgAt s va = some c →
      translate c (memOf s') acc va = translate c (memOf s) acc va :=
    fun c acc h => readSetLocal c acc va (memOf s) (memOf s') (htab c acc h)
  have hm : ∀ {β : Type} (f : Cfg → PhysMem → Option β),
      (∀ c, cfgAt s va = some c → f c (memOf s') = f c (memOf s)) →
      (cfgAt s' va).bind (fun c => f c (memOf s')) = (cfgAt s va).bind (fun c => f c (memOf s)) :=
        by
    intro β f hf
    rw [hc]
    cases h : cfgAt s va with
    | none => exact rfl
    | some c => exact hf c h
  refine ⟨hc, ht, ?_, ?_, ?_⟩
  · exact hm (fun c m => (okResult (translate c m _ va)).bind (fun p => pure p.1))
      (fun c h => by rw [ht c _ h])
  · exact hm (fun c m => (okResult (translate c m _ va)).bind (fun p => pure p.1))
      (fun c h => by rw [ht c _ h])
  · exact hm (fun c m => okResult (translate c m _ va)) (fun c h => by rw [ht c _ h])

end IsaWitness.Std.ArchFacts

end
