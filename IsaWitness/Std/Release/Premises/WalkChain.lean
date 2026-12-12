/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.AsyncCode
import all IsaWitness.Std.Release.Premises.AsyncCode
import all IsaWitness.Std.Release.Premises.AsyncRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

variable {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}

variable {u : State} {acc' : AccessDescriptor}

theorem WalkBytesKept.trans (h : WalkBytesKept s t va acc c)
    (eq : accessOf acc' true = accessOf acc true)
    (k : WalkBytesKept t u va acc' c) : WalkBytesKept s u va acc c := by
  intro a ha i hi
  have hb : a ∈ (translate c (memOf t) (accessOf acc' true) va).reads := by
    rw [eq, h.walk]
    exact ha
  exact (k a hb i hi).trans (h a ha i hi)

theorem WalkBytesKept.reverse (h : WalkBytesKept s t va acc c)
    (eq : accessOf acc' true = accessOf acc true) : WalkBytesKept t s va acc' c := by
  intro a ha i hi
  rw [eq, h.walk] at ha
  exact (h a ha i hi).symm

theorem CodeBytesKept.trans (h : CodeBytesKept s t c acc) (k : CodeBytesKept t u c acc')
    (walk : WalkBytesKept s t s.regs._PC acc c) (pc : t.regs._PC = s.regs._PC)
    (eq : accessOf acc' true = accessOf acc true) : CodeBytesKept s u c acc := by
  intro alt ha pa a g p ok i hi
  have hb : alt ∈ (translate c (memOf t) (accessOf acc' true) t.regs._PC).alts := by
    rw [pc, eq, walk.walk]
    exact ha
  exact (k alt hb pa a g p ok i hi).trans (h alt ha pa a g p ok i hi)

theorem CodeBytesKept.reverse (h : CodeBytesKept s t c acc)
    (walk : WalkBytesKept s t s.regs._PC acc c) (pc : t.regs._PC = s.regs._PC)
    (eq : accessOf acc' true = accessOf acc true) : CodeBytesKept t s c acc' := by
  intro alt ha pa a g p ok i hi
  rw [pc, eq, walk.walk] at ha
  exact (h alt ha pa a g p ok i hi).symm

end
end IsaWitness.Std.Release

