/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Cycle.Proof.FpOnlyNegated
public import IsaWitness.Std.Forms.ScalarFP.Fmov
public import IsaWitness.Std.Forms.ScalarFP.MoveForms
public import IsaWitness.Std.Forms.ScalarFP.FmovGenForm
import all IsaWitness.Std.Forms.ScalarFP.Fmov
import all IsaWitness.Std.Forms.ScalarFP.MoveForms
import all IsaWitness.Std.Forms.ScalarFP.MoveValue
import all IsaWitness.Std.Forms.ScalarFP.FmovGenForm
import all IsaWitness.Std.Forms.ScalarFP.FmovGenValue
import all IsaWitness.Std.Forms.ScalarFP.FmovGenValue.Defs
import all IsaWitness.Std.Forms.ScalarFP.SignValue.Defs
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace AccessExit
variable {W : Footprint} {x : State}

variable {real : Type} [SailReal real]

theorem eodCases {F : Type} {D : Bool → F → Prog} {see : Int} {ks : List Nat}
    (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    {v : F} (h : ∀ b, AccessExit W x (D b v))
    (cs : Case F) (hc : cs ∈ EodCases.cases D see ks) : AccessExit W x (cs.prog real v) := by
  simp only [EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decodePrefix hd hs see ks (h false)
  · exact decodePrefix hd hs see ks (h true)

theorem move (fmt : Format) (d : Fin 32) (source : Move.Source) :
    AccessExit W x (Move.program fmt d source) := by
  unfold Move.program
  exact checkFpen (of_fpStop (FpStop.control.bumps _ (FpStop.writeV _ _)))

theorem moveReg (fmt : Format) (d n : Fin 32) : AccessExit W x (Fmov.move fmt d n) := by
  unfold Fmov.move
  exact checkFpen (of_fpStop (FpStop.peek (FpStop.finish fmt d 0)))

theorem moveGen (k : FmovGen.Kind) (itoF : Bool) (d n : BitVec 5) :
    AccessExit W x (FmovGen.program k itoF d n) := by
  unfold FmovGen.program
  apply checkFpen
  apply of_fpStop
  apply FpStop.peek
  intro fpcr
  apply FpStop.merging
  intro _
  apply FpStop.control.bumps
  unfold FmovGen.movBody
  split
  · apply FpStop.peek
    intro v
    cases k <;> rw [FmovGen.writeF] <;> exact FpStop.writeV _ _
  · exact FpStop.peek fun _ => FpStop.gpr _ _ _

theorem fmovGen [SailReal.Laws real] (bti : Bool) (v : FmovGen.Fields) :
    AccessExit W x (FmovGen.body real bti v) := by
  rw [FmovGen.body, Case.ofLawful_prog]
  apply closed.bumps
  have good (k : FmovGen.Kind) : AccessExit W x (FmovGen.valid bti k v) :=
    eodW bti (moveGen _ _ _ _)
  have bad : AccessExit W x (FmovGen.invalid bti) := eodW bti AccessExit.undefined
  unfold FmovGen.tail
  repeat' first | exact bad | apply good | apply closed.test | split

theorem fmovGenCases [SailReal.Laws real] (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : FmovGen.Fields) (cs : Case FmovGen.Fields) (hc : cs ∈ FmovGen.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  realCases (D := FmovGen.body) hd hs (fun b => fmovGen b v) cs hc

theorem fmov (bti : Bool) (v : Fmov.Fields) :
    AccessExit W x (Fmov.body bti v) := by
  have good (fmt : Format) : AccessExit W x (Fmov.valid bti fmt v) :=
    closed.bumps _ (eodW bti (moveReg _ _ _))
  have bad : AccessExit W x (Fmov.invalid bti) := eodW bti AccessExit.undefined
  unfold Fmov.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fmovCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : Fmov.Fields) (cs : Case Fmov.Fields) (hc : cs ∈ Fmov.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  eodCases (D := Fmov.body) hd hs (fun b => fmov b v) cs hc

theorem fcsel (bti : Bool) (v : Fcsel.Fields) :
    AccessExit W x (Fcsel.body bti v) := by
  have good (fmt : Format) : AccessExit W x (Fcsel.valid bti fmt v) :=
    eodW bti (move _ _ _)
  have bad : AccessExit W x (Fcsel.invalid bti) := eodW bti AccessExit.undefined
  unfold Fcsel.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fcselCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : Fcsel.Fields) (cs : Case Fcsel.Fields) (hc : cs ∈ Fcsel.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  eodCases (D := Fcsel.body) hd hs (fun b => fcsel b v) cs hc

theorem fmovimm (bti : Bool) (v : FmovImm.Fields) :
    AccessExit W x (FmovImm.body bti v) := by
  have good (fmt : Format) : AccessExit W x (FmovImm.valid bti fmt v) :=
    eodW bti (move _ _ _)
  have bad : AccessExit W x (FmovImm.invalid bti) := eodW bti AccessExit.undefined
  unfold FmovImm.body
  cases Format.select v.ftype with
  | none => exact bad
  | some f => cases f with
    | half => exact closed.test (good .half) bad
    | single => exact good .single
    | double => exact good .double

theorem fmovimmCases (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (v : FmovImm.Fields) (cs : Case FmovImm.Fields) (hc : cs ∈ FmovImm.spec.cases) :
    AccessExit W x (cs.prog real v) :=
  eodCases (D := FmovImm.body) hd hs (fun b => fmovimm b v) cs hc

end AccessExit
end
end IsaWitness.Std.Cycle.Proof
