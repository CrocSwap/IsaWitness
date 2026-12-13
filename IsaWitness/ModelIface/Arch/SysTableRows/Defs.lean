/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.SysTableRows.Defs
public import IsaWitness.ModelIface.Arch.LoadStore.Pair
public import IsaWitness.Base.Interface.Readiness

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! The proof interface for keyed EL0 system-register rows, and the exact NZCV rows. -/
-- CORE: turn source-wrapper state transitions into keyed program soundness and bind exact trap
-- calls.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SysTable
open Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

omit hMF in
def accessReady (r : Regs) : Bool :=
  (r.PSTATE.EL == EL0) && (r.PSTATE.nRW == 0#1) && featureAt r .FEAT_AA64EL0 &&
    !featureAt r .FEAT_AA32EL1 && !featureAt r .FEAT_AA32EL2 && !featureAt r .FEAT_AA32EL3 &&
    !featureAt r .FEAT_TME

omit hMF in
def writeReady (r : Regs) : Bool :=
  accessReady r && decide (0 ≤ pmuNum r ∧ pmuNum r ≤ 31)

omit hMF in
def writeSites (r : Regs) : List Nat := [2897] ++ pmuMaskSites r ++ [2898, 2899]

omit hMF in
def readRow (u : UserSysReg) (reads : List Loc) (get : Regs → BitVec 64)
    (get_reads : ∀ r r', Agree reads r r' → get r = get r')
    (guard : Regs → Bool) (sites : Regs → List Nat) : SysRow :=
  ⟨u.key, .read, reads, [], get, fun _ r => r, get_reads, fun _ _ => rfl, guard, sites, ⟨u, rfl,
      .inl rfl⟩⟩

omit hMF in
def writeRow (u : UserSysReg) (hw : u.writable = true) (writes : List Loc) (put : BitVec 64 → Regs →
    Regs)
    (put_frames : ∀ v, Footprint.Frames writes (put v))
    (guard : Regs → Bool) (sites : Regs → List Nat) : SysRow :=
  ⟨u.key, .write, [], writes, fun _ => 0#64, put, fun _ _ _ => rfl, put_frames, guard, sites, ⟨u,
      rfl, .inr hw⟩⟩

omit hMF in
def readEffect (row : SysRow) (t : BitVec 5) (s : State) :=
  let u := skipState (row.sites s.regs) s
  { u with regs := writeX64 t (row.get s.regs) s.regs }

omit hMF in
def writeEffect (row : SysRow) (t : BitVec 5) (s : State) :=
  let u := skipState (row.sites s.regs) s
  { u with regs := row.put (rd64 t s.regs) s.regs }

omit hMF in
def nzcvValue (r : Regs) : BitVec 64 :=
  (0#32 +++ (r.PSTATE.N +++ (r.PSTATE.Z +++ (r.PSTATE.C +++ r.PSTATE.V)))) +++ 0#28

omit hMF in
def nzcvRead : SysRow :=
  readRow UserSysReg.nzcv [.nzcv] nzcvValue
    (fun r r' h => by
      have hx := h .nzcv (by simp)
      exact (show nzcvValue r = nzcvValue (Loc.nzcv.copy r r') from rfl).trans (congrArg nzcvValue
          hx))
    accessReady (fun _ => [2895, 2896])

omit hMF in
def nzcvUpdate (value : BitVec 64) (r : Regs) : Regs :=
  let bits := Sail.BitVec.extractLsb value 31 28
  { r with PSTATE := { r.PSTATE with
      N := Sail.BitVec.extractLsb bits 3 3
      Z := Sail.BitVec.extractLsb bits 2 2
      C := Sail.BitVec.extractLsb bits 1 1
      V := Sail.BitVec.extractLsb bits 0 0 } }

omit hMF in
def nzcvWrite : SysRow :=
  writeRow UserSysReg.nzcv rfl [.nzcv] nzcvUpdate
    (fun v r => by rfl) writeReady writeSites


end IsaWitness.Std.SysTable
end
