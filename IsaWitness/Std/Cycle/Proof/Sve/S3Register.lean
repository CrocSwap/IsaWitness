/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CallsQLS308
public import IsaWitness.Std.Cycle.Proof.S3DrawsCntd
import all IsaWitness.Std.Cycle.Proof.S3CallsQLS308
import all IsaWitness.Std.Cycle.Proof.S3DrawsCntd
public import IsaWitness.Std.Forms.Sve.Cntb.Effects
public import IsaWitness.Std.Forms.Sve.Dup.Effects
public import IsaWitness.Std.Forms.Sve.Ptrue.Effects
public import IsaWitness.Std.Forms.Sve.Whilelo.Effects
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Model.BtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdAccess IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof.Sve
open S3CallArgsAuto S3Draws S3CallsQ
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

private def Good (p : Prog) : Prop := p.DrawsSafe ∧ ∀ G, p.CallArgs ExcArgsOK G

private theorem closed : ControlClosed Good :=
  ⟨fun h k => ⟨⟨h.1,k.1⟩, fun _ => ⟨h.2 _, k.2 _⟩⟩, fun h => ⟨h.1,fun _ => h.2 _⟩⟩

private theorem setup {p : Prog} (h : Good p) :
    Good (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  closed.test (lengthSetup closed true h) (lengthSetup closed false h)

private theorem guard (b : Bool) {p : Prog} (h : Good p) :
    Good (gate b (EodCases.eodW b (SveAccess.checkSVE p))) := by
  have t := SveAccess.checkSVE_closed cntd_dclosed cntd_denter cntd_dfp cntd_dundef h.1
  exact closed.test ⟨cntd_deod b t, cntd_eod b (cntd_check h.2)⟩
    ⟨cntd_deod b cntd_dundef, cntd_eod b (fun _ => trivial)⟩

private theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, Good (k v)) :
    Good (.peek f k) := ⟨fun v => (h v).1, fun _ v => (h v).2 _⟩

private theorem vlGuard (b : Bool) {k : Nat → Prog} (h : ∀ vl, Good (k vl)) :
    Good (withVL fun vl => gate b (EodCases.eodW b (SveAccess.checkSVE (k vl)))) :=
  setup (peek (fun v => guard b (h v)))

private theorem bits {n site : Nat} {k : BitVec n → Prog} (h : ∀ v, Good (k v)) :
    Good (.choose site (.bits n) k) := ⟨⟨trivial,fun v => (h v).1⟩,fun _ v => (h v).2 _⟩

private theorem pred {n : Nat} (pd : Fin 16) (v : BitVec n) : Good (Write.writeP pd v) :=
  setup ⟨⟨trivial,fun _ => trivial⟩,fun _ _ => trivial⟩

private theorem cntb (b : Bool) (x : Cntb.Fields) : Good (Cntb.body b x) :=
  guard b (p := Cntb.finish x.imm4 x.pattern x.rd) (setup ⟨trivial,fun _ => trivial⟩)

private theorem dup (b : Bool) (x : Dup.Fields) : Good (Dup.body b x) := by
  unfold Dup.body
  apply vlGuard
  intro vl
  unfold Dup.finish
  apply closed.bump
  apply peek
  intro v
  apply bits
  intro init
  exact setup ⟨⟨trivial,fun _ => trivial⟩,fun _ _ => trivial⟩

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
  exact ⟨(pred _ _).1, fun _ => (pred _ _).2 _⟩

private theorem cases_ok {F : Type} {body : Bool → F → Prog} (h : ∀ b x, Good (body b x))
    (see : Int) (c : Case F) (hc : c ∈ EodCases.cases body see [])
    (real : Type) [SailReal real] (x : F) :
    (c.prog real x).DrawsSafe ∧ (c.prog real x).CallArgs PartTakenQ (fun _ => True) := by
  have each (b : Bool) : Good (BtiStep.decodePrefix see [] (body b x)) :=
    ⟨(h b x).1, fun _ => (h b x).2 _⟩
  rcases List.mem_cons.1 hc with rfl | tail
  · exact ⟨(each false).1, callArgs_partTakenQ ((each false).2 _)⟩
  · obtain rfl := List.mem_singleton.mp tail
    exact ⟨(each true).1, callArgs_partTakenQ ((each true).2 _)⟩

public theorem cntb_draws_calls (see : Int) (c : Case Cntb.Fields)
    (hc : c ∈ EodCases.cases Cntb.body see []) (real : Type) [SailReal real] (x : Cntb.Fields) :
    (c.prog real x).DrawsSafe ∧ (c.prog real x).CallArgs PartTakenQ (fun _ => True) :=
  cases_ok cntb see c hc real x

public theorem dup_draws_calls (see : Int) (c : Case Dup.Fields)
    (hc : c ∈ EodCases.cases Dup.body see []) (real : Type) [SailReal real] (x : Dup.Fields) :
    (c.prog real x).DrawsSafe ∧ (c.prog real x).CallArgs PartTakenQ (fun _ => True) :=
  cases_ok dup see c hc real x

public theorem ptrue_draws_calls (see : Int) (c : Case Ptrue.Fields)
    (hc : c ∈ EodCases.cases Ptrue.body see []) (real : Type) [SailReal real] (x : Ptrue.Fields) :
    (c.prog real x).DrawsSafe ∧ (c.prog real x).CallArgs PartTakenQ (fun _ => True) :=
  cases_ok ptrue see c hc real x

public theorem whilelo_draws_calls (see : Int) (c : Case Whilelo.Fields)
    (hc : c ∈ EodCases.cases Whilelo.body see []) (real : Type) [SailReal real] (x : Whilelo.Fields) :
    (c.prog real x).DrawsSafe ∧ (c.prog real x).CallArgs PartTakenQ (fun _ => True) :=
  cases_ok whilelo see c hc real x

end IsaWitness.Std.Cycle.Proof.Sve
