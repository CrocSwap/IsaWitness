/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.AccessOrdering
public import IsaWitness.Std.Forms.ScalarFP.SignValue
import all IsaWitness.Std.Forms.ScalarFP.SignValue.Defs
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3TakenFp
import all IsaWitness.Std.Cycle.Proof.S3ProjFrame
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.AccessOrdering
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Proof.BtiCallProjection
import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace AccessExit
variable {W : Footprint} {x : State}

theorem bteCall (p : Prog) : AccessExit W x (EodCases.bteCall p) := by
  intro G hG t hg hi u
  have hr : FormExitFP (EodCases.bteCall .done) x t :=
    call_done (c := fun s => .exc (.branchTargetException (pcBits s)))
      (fun v _ hv => btiCall_projection hv (pcBits v)) G ⟨hG.1, fun _ => trivial⟩ t hg hi
  have eq : (EodCases.bteCall p).run t = (EodCases.bteCall .done).run t := by
    unfold EodCases.bteCall
    rw [Prog.run_call, Prog.run_call]
    cases hrun : (Call.exc (.branchTargetException (pcBits t))).run t with
    | ok v s => exact (S3CallArgsAuto.dead_bte hrun).elim
    | error => rfl
  rw [eq]
  exact hr u

theorem eodW (bti : Bool) {p : Prog} (h : AccessExit W x p) :
    AccessExit W x (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact closed.test (bteCall p) h

theorem decodePrefix (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    (see : Int) (ks : List Nat) {p : Prog} (h : AccessExit W x p) :
    AccessExit W x (BtiStep.decodePrefix see ks p) := by
  intro G hG t hg hi u
  let z := {t with regs := Register.SEE.set see t.regs}
  have hc : CensusSet W (fun _ => Register.SEE.set see) [.bInt .SEE] :=
    ⟨by simpa using hs, Or.inl (by decide +kernel)⟩
  have hz : ExecInvP W x z :=
    ⟨execInvW_set_census W hd _ _ hc (by decide +kernel) (fun _ => BtiStep.see_frames see) t hi.1,
     fun k hk => UserView.LocAlg.agreeAt_trans (hi.2 k hk)
       (agree_of_disjointP (ls := userLocs) (BtiStep.see_frames see) (by decide +kernel) t.regs k hk)⟩
  have eq := (projRegs_of_execInvP hz).trans (projRegs_of_execInvP hi).symm
  obtain ⟨bad,taken⟩ := (closed.bumps ks h) _ hG z ⟨t,hg,rfl⟩ hz u
  exact ⟨fun e he hk hw => (bad e he hk hw).trans eq,
    fun he => (takenRegsFP_congr eq).1 (taken he)⟩

theorem realCases {F : Type} {D : Sign.RealEndOfDecode.Program F} {see : Int}
    (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W)
    {real : Type} [SailReal real] {v : F} (h : ∀ b, AccessExit W x (D real b v))
    (cs : Case F) (hc : cs ∈ Sign.RealEndOfDecode.cases D see) :
    AccessExit W x (cs.prog real v) :=
  Sign.RealEndOfDecode.all_cases (P := fun c => AccessExit W x (c.prog real v))
    (decodePrefix hd hs see [] (h false)) (decodePrefix hd hs see [] (h true)) cs hc

end AccessExit
end
end IsaWitness.Std.Cycle.Proof
