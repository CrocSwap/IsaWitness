/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.SysTableDczid
public import IsaWitness.Std.Arch.SysTableFp

@[expose] public section

/-! Certified EL0 system-register keys and their normal instruction interface. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false

/-- Source-selected exception destination, syndrome class, and pre-entry oracle sites. -/
structure Trap where
  sites : List Nat
  el : BitVec 2
  ec : Int

/-- A table entry carries its no-trap proof and its typed trap resolution. -/
structure Entry where
  row : SysRow
  sound : row.Sound
  trapAt : Regs → Option Trap
  trap_sound : ∀ (t : BitVec 5) (s : State) (trap : Trap), trapAt s.regs = some trap →
    row.run t s = (trapProg trap.sites trap.el trap.ec).run s

def plain (row : SysRow) (sound : row.Sound) : Entry :=
  ⟨row, sound, fun _ => none, fun _ _ _ h => by cases h⟩

def withFgt (row : SysRow) (sound : row.Sound)
    (ready : Regs → Bool) (trapBit : Regs → BitVec 1) (sites : Regs → List Nat)
    (soundTrap : ∀ t s, ready s.regs = true → fgtAt s.regs (trapBit s.regs) = true →
      row.run t s = (trapProg (sites s.regs) EL2 24).run s) : Entry where
  row := row
  sound := sound
  trapAt := fun r => if ready r && fgtAt r (trapBit r) then some ⟨sites r, EL2, 24⟩ else none
  trap_sound := by
    intro t s trap ht
    split at ht
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      cases ht
      exact soundTrap t s hc.1 hc.2
    · cases ht

def withFp (row : SysRow) (sound : row.Sound) (ready : Regs → Bool) (sites : Regs → List Nat)
    (soundTrap : ∀ t s, ready s.regs = true → ∀ el ec, (fpGateAt s.regs).2 = .trap el ec →
      row.run t s = (trapProg (sites s.regs) el ec).run s) : Entry where
  row := row
  sound := sound
  trapAt := fun r =>
    if ready r then
      match (fpGateAt r).2 with
      | .trap el ec => some ⟨sites r, el, ec⟩
      | _ => none
    else none
  trap_sound := by
    intro t s trap ht
    split at ht
    · rename_i hr
      cases hg : (fpGateAt s.regs).2 <;> simp only [hg] at ht
      · cases ht
      · cases ht
      · cases ht
        exact soundTrap t s hr _ _ hg
    · cases ht

/-- All supported EL0 read and write directions. -/
def entries : List Entry :=
  [withFgt tpidrReadRow tpidrRead_sound accessReady tpidrReadBit fgtReadSites tpidrRead_trap,
   withFgt tpidrWriteRow tpidrWrite_sound writeReady tpidrWriteBit fgtWriteSites tpidrWrite_trap,
   withFgt tpidrroReadRow tpidrroRead_sound accessReady tpidrroReadBit fgtReadSites tpidrroRead_trap,
   plain nzcvRead nzcvRead_sound, plain nzcvWrite nzcvWrite_sound,
   withFp fpcrReadRow fpcrRead_sound accessReady fpReadSites fpcrRead_trap,
   withFp fpcrWriteRow fpcrWrite_sound writeReady fpWriteSites fpcrWrite_trap,
   withFp fpsrReadRow fpsrRead_sound accessReady fpReadSites fpsrRead_trap,
   withFp fpsrWriteRow fpsrWrite_sound writeReady fpWriteSites fpsrWrite_trap,
   withFgt dczidReadRow dczidRead_sound accessReady dczidReadBit fgtReadSites dczidRead_trap]

def lookup (key : BitVec 16) (dir : SysDir) : Option Entry :=
  entries.find? (fun e => e.row.key == key && decide (e.row.dir = dir))

/-- Resolve a proved trap to its typed call. The row's own program covers the other inputs. -/
def Entry.program (e : Entry) (t : BitVec 5) : Prog :=
  .peek e.trapAt fun
    | none => e.row.prog t
    | some trap => trapProg trap.sites trap.el trap.ec

end
end IsaWitness.Std.SysTable
