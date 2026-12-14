/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.WalkDisjoint
public import IsaWitness.Cycle.Interface.L6Premises

@[expose] public noncomputable section

/-! # L6 Lane L3A (M8): `AsyncCode` — `WalkBytesKept` and `CodeBytesKept` locality lemmas -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false

/-- Equality of stored bytes at the old walk's descriptor addresses. -/
def WalkBytesKept (s t : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop :=
  ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
    ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i)

/-- Equality of stored bytes at every successful fetch alternative's 4 instruction bytes. -/
def CodeBytesKept (s t : State) (c : Cfg) (acc : AccessDescriptor) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
    ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4,
      t.mem.get? (pa + i) = s.mem.get? (pa + i)

theorem WalkBytesKept.walk [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (h : WalkBytesKept s t va acc c) :
    translate c (memOf t) (accessOf acc true) va =
    translate c (memOf s) (accessOf acc true) va := by
  apply hPW.readSetLocal
  intro a ha i hi
  have e := h a ha i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?] at e
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e]

theorem WalkBytesKept.of_fold {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {ws : List (Nat × BitVec 8)}
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (desc : ∀ w ∈ ws, ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
      ∀ i < 8, w.1 ≠ a + i) :
    WalkBytesKept s t va acc c := fun a ha i hi => by
  rw [mem]
  exact fold_bytes_outside ws s.mem (fun w hw => desc w hw a ha i hi)

theorem CodeBytesKept.of_fold {s t : State} {acc : AccessDescriptor} {c : Cfg}
    {ws : List (Nat × BitVec 8)}
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (code : ∀ w ∈ ws, ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i) :
    CodeBytesKept s t c acc := fun alt ha pa a g p ok i hi => by
  rw [mem]
  exact fold_bytes_outside ws s.mem (fun w hw => code w hw alt ha pa a g p ok i hi)

theorem CodeBytesKept.updated {s t : State} {acc : AccessDescriptor} {c : Cfg}
    (code : CodeBytesKept s t c acc)
    {alt : Alt} (ha : alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts)
    {pa a g p} (ok : alt.outcome = .ok pa a g p) (i : Nat) (hi : i < 4) :
    (applyUpdate c.ee t.mem alt.update).get? (pa + i) =
    (applyUpdate c.ee s.mem alt.update).get? (pa + i) :=
  applyUpdate_get?_congr c.ee t.mem s.mem alt.update (pa + i) (code alt ha pa a g p ok i hi)

theorem CodeBytesKept.word {s t : State} {acc : AccessDescriptor} {c : Cfg}
    (code : CodeBytesKept s t c acc)
    {alt : Alt} (ha : alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts)
    {pa a g p} (ok : alt.outcome = .ok pa a g p) :
    readWordLE (applyUpdate c.ee t.mem alt.update) pa =
    readWordLE (applyUpdate c.ee s.mem alt.update) pa :=
  readWordLE_congr (fun i hi => code.updated ha ok i hi)

theorem wordFetch357S_of_local [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {c : Cfg} {acc : AccessDescriptor}
    (regs : t.regs = s.regs) (walk : WalkBytesKept s t s.regs._PC acc c)
    (code : CodeBytesKept s t c acc) (hw : WordFetch357S s c acc) :
    WordFetch357S t c acc := by
  intro alt ha pa a g p ok
  rw [regs, walk.walk] at ha
  rw [code.word ha ok]
  exact hw alt ha pa a g p ok

end IsaWitness.Cycle.Proof.L6.L3A
