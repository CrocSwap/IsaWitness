module
public import IsaWitness.Forms.Proof.SveV1.B.Finish
public import IsaWitness.Forms.Proof.SveV1.P.VLRules

public section
namespace IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.SimdAccess SimdControlFacts SveAccess
set_option autoImplicit false
set_option maxRecDepth 12000

section
variable {P : Prog → Prop}
variable (closed : ControlClosed P)
variable (enter : ∀ kind code target, P (enterTrap kind code target))
include closed enter

private theorem routeTrap_closed (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    P (routeTrap kind code target) := by
  unfold routeTrap
  split
  · apply SimdControlFacts.askEL2 closed
    intro enabled
    cases enabled
    · exact enter _ _ _
    · exact closed.test (enter _ _ _) (enter _ _ _)
  · exact enter _ _ _

private theorem vectorTrap_closed (stream : Bool) (target : BitVec 2) : P (vectorTrap
    stream target) := by
  cases stream <;> exact routeTrap_closed closed enter _ _ _

variable (fp : ∀ target, P (fpTrap target)) (undef : P (.raise (fun _ => .Error_Undefined ())))
include fp undef

private theorem vectorEL3_closed (stream : Bool) {next : Prog} (h : P next) : P
    (checkVectorEL3 stream next) := by
  unfold checkVectorEL3
  apply closed.test
  · cases stream
    · exact closed.test undef (vectorTrap_closed closed enter _ _)
    · exact vectorTrap_closed closed enter true EL3
  · cases stream
    · exact SimdControlFacts.checkEL3 closed h fp undef
    · exact closed.test (fp EL3) h

private theorem vectorEL2_closed (stream : Bool) {next : Prog} (h : P next) : P
    (checkVectorEL2 stream next) := by
  have tail := vectorEL3_closed closed enter fp undef stream h
  unfold checkVectorEL2
  apply SimdControlFacts.askEL2 closed
  intro enabled
  cases enabled
  · exact tail
  · exact closed.test (vectorTrap_closed closed enter _ _)
      (closed.test (closed.test (fp EL2) tail) (closed.test (fp EL2) tail))

private theorem vectorMode_closed (stream : Bool) {next : Prog} (h : P next) : P
    (checkVectorMode stream next) := by
  have tail := vectorEL2_closed closed enter fp undef stream h
  unfold checkVectorMode
  apply closed.bump
  apply SimdControlFacts.askHost closed
  intro host
  cases host
  · exact closed.test (vectorTrap_closed closed enter _ _) (closed.test (fp EL1) tail)
  · exact tail

private theorem checkSVE_closed {next : Prog} (h : P next) : P (checkSVE next) := by
  unfold checkSVE
  exact closed.test (vectorMode_closed closed enter fp undef true h)
    (closed.test (vectorMode_closed closed enter fp undef true (routeTrap_closed closed
        enter _ _ _))
      (vectorMode_closed closed enter fp undef false h))

end
variable {ld : Bool} {ks : List Nat}
namespace Effects

private theorem closed : ControlClosed (Effects ld ks) :=
  ⟨fun a b => ⟨.test a.writes b.writes, .test a.callsOk b.callsOk,
    .test a.choices b.choices, .test a.kinds b.kinds, a.draws, b.draws⟩,
   fun a => ⟨.bump a.writes, .bump a.callsOk, .bump a.choices, .bump a.kinds, a.draws⟩⟩

private theorem enter (s1 : 721 ∈ ks) (s2 : 137 ∈ ks) (s3 : 6 ∈ ks)
    (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    Effects ld ks (enterTrap kind code target) := by
  unfold enterTrap
  refine choose s1 Kit.Draws.Rules.pure_ExceptionRecord fun _ =>
    choose s2 Kit.Draws.Rules.pure_PASpace fun _ => choose s3 trivial fun _ => ?_
  exact ⟨.call fun _ => .done,
    .call (by intro; simp [calls, Call.kind, Exc.kind]) fun _ => .done,
    .call fun _ => .done, .call fun _ => .done, fun _ => trivial⟩

private theorem fp (el : BitVec 2) : Effects ld ks (fpTrap el) :=
  ⟨.call fun _ => .done,
    .call (by intro; simp [calls, Call.kind, Exc.kind]) fun _ => .done,
    .call fun _ => .done, .call fun _ => .done, fun _ => trivial⟩

theorem undef : Effects ld ks Cntd.undef :=
  ⟨.raise,.raise,.raise,.raise (fun _ => List.mem_cons_self),trivial⟩

theorem access (s1 : 721 ∈ ks) (s2 : 137 ∈ ks) (s3 : 6 ∈ ks) {p : Prog}
    (h : Effects ld ks p) : Effects ld ks (checkSVE p) :=
  checkSVE_closed closed (enter s1 s2 s3) fp undef h

private theorem eod (b : Bool) {p : Prog} (h : Effects ld ks p) :
    Effects ld ks (EodCases.eodW b p) :=
  ⟨Kit.Writes.Rules.eodW b h.writes, Kit.Calls.Rules.eodW b h.callsOk (by simp [calls]),
    Kit.Choices.Rules.eodW b h.choices, Kit.Raises.Rules.eodW b h.kinds,
    Kit.Draws.Rules.eodW b h.draws⟩

theorem guarded (b : Bool) {p : Prog} (h : Effects ld ks p) :
    Effects ld ks (gate b (EodCases.eodW b p)) :=
  closed.test (eod b h) (eod b undef)

theorem decoded (see : Int) (k : Nat → Prog) (h : ∀ n, Effects ld ks (k n)) :
    Effects ld ks (BtiStep.decodePrefix see [] (withVL k)) :=
  ⟨.setRegs (by
    intro l hl
    simp only [BtiStep.seeFootprint, List.mem_singleton] at hl
    cases ld <;> simp [hl, loadWrites, storeWrites]) (vlWrites k fun n => (h n).writes),
    .setRegs (vlCalls k fun n => (h n).callsOk),
    .setRegs (vlChoices k fun n => (h n).choices),
    .setRegs (vlRaises k fun n => (h n).kinds), vlDraws k fun n => (h n).draws⟩

end Effects
end IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
