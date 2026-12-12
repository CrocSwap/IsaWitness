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

theorem WalkBytesKept.of_insert {x : Nat} {b : BitVec 8} (mem : t.mem = s.mem.insert x b)
    (away : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
      ∀ i < 8, x ≠ a + i) : WalkBytesKept s t va acc c := by
  intro a ha i hi
  rw [mem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_insert]
  simp [away a ha i hi]

theorem fold_bytes_outside (m : Std.ExtHashMap Nat (BitVec 8))
    (ws : List (Nat × BitVec 8)) (q : Nat) (away : ∀ w ∈ ws, w.1 ≠ q) :
    (ws.foldl (fun a w => a.insert w.1 w.2) m).get? q = m.get? q := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih _ (fun z hz => away z (List.mem_cons_of_mem _ hz))]
    simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, away w List.mem_cons_self]

theorem WalkBytesKept.of_fold {ws : List (Nat × BitVec 8)}
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads,
      ∀ i < 8, w.1 ≠ a + i) : WalkBytesKept s t va acc c := by
  intro a ha i hi
  rw [mem]
  exact fold_bytes_outside _ _ _ (fun w hw => away w hw a ha i hi)

theorem CodeBytesKept.of_fold {ws : List (Nat × BitVec 8)}
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i) :
    CodeBytesKept s t c acc := by
  intro alt ha pa a g p ok i hi
  rw [mem]
  exact fold_bytes_outside _ _ _ (fun w hw => away w hw alt ha pa a g p ok i hi)

end
end IsaWitness.Std.Release

