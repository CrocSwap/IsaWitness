/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.DropFinalFacts
public import IsaWitness.Std.Cycle.Proof.S3Exact.Defs
import all IsaWitness.Std.Cycle.Proof.S3Exact.Defs
import all IsaWitness.Std.Kit.UserView.SimdEffectsAuto
public import IsaWitness.Std.Forms.Sve.Ptrue.Effects
public import IsaWitness.Std.Forms.Sve.Whilelo.Effects
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Model.BtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdAccess IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof.Sve
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
open IsaWitness.Std.UserView.SimdEffectsAuto

private def Good (p : Prog) : Prop := p.dropFinal.Writes s3DataLocs

private theorem closed : ControlClosed Good :=
  ⟨fun h k => Prog.Writes.test h k, fun h => Prog.Writes.bump h⟩

private theorem enter (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    Good (SveAccess.enterTrap kind code target) := by
  apply Prog.dropFinal_writes
  unfold SveAccess.enterTrap
  simd_effects_auto

private theorem fp (target : BitVec 2) : Good (fpTrap target) := by
  apply Prog.dropFinal_writes
  unfold fpTrap
  simd_effects_auto

private theorem undef : Good undefinedBody := Prog.Writes.raise

private theorem eod (b : Bool) {p : Prog} (h : Good p) : Good (EodCases.eodW b p) := by
  cases b
  · exact h
  · exact closed.test (Prog.Writes.call fun _ => h) h

private theorem guard (b : Bool) {p : Prog} (h : Good p) :
    Good (gate b (EodCases.eodW b (SveAccess.checkSVE p))) :=
  closed.test (eod b (SveAccess.checkSVE_closed closed enter fp undef h)) (eod b undef)

private theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, Good (k v)) :
    Good (.peek f k) := Prog.Writes.peek h

private theorem setup {p : Prog} (h : Good p) :
    Good (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  closed.test (lengthSetup closed true h) (lengthSetup closed false h)

private theorem bits {n site : Nat} {k : BitVec n → Prog} (h : ∀ v, Good (k v)) :
    Good (.choose site (.bits n) k) := Prog.Writes.choose h

private theorem pred {n : Nat} (pd : Fin 16) (v : BitVec n) : Good (Write.writeP pd v) := by
  apply setup
  exact Prog.Writes.choose fun _ => Prog.Writes.done

private theorem vlGuard (b : Bool) {k : Nat → Prog} (h : ∀ vl, Good (k vl)) :
    Good (withVL fun vl => gate b (EodCases.eodW b (SveAccess.checkSVE (k vl)))) :=
  setup (peek (fun v => guard b (h v)))

private theorem push {g fp fr k} (hw : fp ⊆ s3DataLocs) (h : Good k) :
    Good (.setRegs g fp fr k) := by
  unfold Good
  rw [Prog.dropFinal]
  split
  · exact .done
  · exact .setRegs hw h

private theorem ptrue (b : Bool) (x : Ptrue.Fields) : Good (Ptrue.body b x) := by
  unfold Ptrue.body
  apply vlGuard
  intro vl
  apply setup
  apply closed.bump
  apply bits
  exact fun _ => pred _ _

private theorem whilelo (b : Bool) (x : Whilelo.Fields) : Good (Whilelo.body b x) := by
  unfold Whilelo.body
  apply vlGuard
  intro vl
  apply peek
  intro a
  apply peek
  intro v
  apply bits
  intro init
  unfold Whilelo.commit
  apply Prog.Writes.skip
  apply push
  · intro l hl
    rw [List.mem_singleton] at hl
    subst l
    simp only [s3DataLocs, List.mem_append]; have hw : Loc.nzcv ∈ censusDataLocs := by decide
    simp [hw]
  · exact pred _ _

private theorem cases_ok {F : Type} {body : Bool → F → Prog} (h : ∀ b x, Good (body b x))
    (see : Int) (c : Case F) (hc : c ∈ EodCases.cases body see [])
    (real : Type) [SailReal real] (x : F) :
    (c.prog real x).dropFinal.Writes s3DataLocs := by
  have each (b : Bool) : Good (BtiStep.decodePrefix see [] (body b x)) := by
    apply push _ (h b x)
    intro l hl
    simp only [BtiStep.seeFootprint, List.mem_singleton] at hl
    subst l
    simp only [s3DataLocs, List.mem_append]; have hw : Loc.bInt .SEE ∈ censusDataLocs := by decide
    simp [hw]
  rcases List.mem_cons.1 hc with rfl | tail
  · exact each false
  · obtain rfl := List.mem_singleton.mp tail
    exact each true

public theorem ptrue_dropFinal_writes (see : Int) (c : Case Ptrue.Fields)
    (hc : c ∈ EodCases.cases Ptrue.body see []) (real : Type) [SailReal real] (x : Ptrue.Fields) :
    (c.prog real x).dropFinal.Writes s3DataLocs :=
  cases_ok ptrue see c hc real x

public theorem whilelo_dropFinal_writes (see : Int) (c : Case Whilelo.Fields)
    (hc : c ∈ EodCases.cases Whilelo.body see []) (real : Type) [SailReal real] (x : Whilelo.Fields) :
    (c.prog real x).dropFinal.Writes s3DataLocs :=
  cases_ok whilelo see c hc real x

end IsaWitness.Std.Cycle.Proof.Sve
