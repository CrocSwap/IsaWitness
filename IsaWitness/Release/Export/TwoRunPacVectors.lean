/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunPacProgram
public import IsaWitness.Release.Export.TwoRunSimdGate

/-! PACIASP and AUTIASP preserve vector access in a user cycle.
They preserve the low 128 bits of every vector register. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.PacVectors
open IsaWitness.ModelIface.Step.Pac (NotTrapped)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Release.Export.Walk (Ready BranchOk)
open IsaWitness.Release.Export.Walk.Pac (btc_self link_run no_bti pad_run see_get see_twice)
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl.Forms.AddSubShift (writeX64)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open IsaWitness.Release.Export.SvebM1b (case_transfer reachFetchHyp kit_hend_of hfw_of_fetch userKept_of_endAgree)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves

local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
local notation "Prepare" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.prepareSP
local notation "SignProg" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.executeProg
  IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "CheckProg" => IsaWitness.Forms.Impl.Forms.System.PacHint.program true
  IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "Pad" => IsaWitness.Forms.Impl.EodCases.eodW
local notation "Lead" => IsaWitness.Forms.Impl.BtiStep.decodePrefix

private def Body (q u : Regs) : Prop := ∃ k b a v, u = after k b a v q

private def BodyOrUp (q : Regs) (result : EStateM.Result (Sail.Error ArmFull.exception) State Unit) : Prop :=
  (∃ u, result = .ok () u ∧ Body q u.regs) ∨
  ∃ u, result = .error (.User (.Error_ExceptionTaken ())) u ∧ u.regs.PSTATE.EL ≠ 0#2

private theorem call_body {z : State} {op : PacOp} {q : Regs} {k : Int} {b : Bool}
    (hz : z.regs = Register.BTypeCompatible.set b (Register.SEE.set k q))
    (h : EndsOrUp z op.run z) :
    BodyOrUp q ((Prog.call (fun _ => Call.pac op) fun w =>
      .setRegs (fun _ => writeX64 30#5 w)
        [.gpr ⟨30, by decide⟩] .done).run z) := by
  rcases h with ⟨v, h⟩ | ⟨u, go, up⟩
  · obtain ⟨u, a, go, -, e⟩ := link_run h
    refine .inl ⟨u, go, k, b, a, v, ?_⟩
    rw [e, hz]
    rfl
  · refine .inr ⟨u, ?_, up⟩
    have r' : (Call.pac op).run z = .error (.User (.Error_ExceptionTaken ())) u := go
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, r']

private theorem check_word_body {s : State} {pc : BitVec 64} (r : Ready s pc checkWord)
    (bt : BranchOk s)
    (on : featureAt (seeReset s).regs .FEAT_PAuth = true) (nt : NotTrapped (seeReset s).regs)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32}
    (hre : ReachExec (seeReset s) sF sX drawn checkWord)
    (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields)
    (hcl : classify fullInventory checkWord = some d) (hcs : cs ∈ d.witness.spec.cases) :
    BodyOrUp sX.regs ((cs.prog Rat d.fields).run sX) := by
  have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _
    IsaWitness.Forms.Impl.Forms.System.Autia.data rfl
    checkWord (by decide +kernel) ⟨1#1, 1#1⟩ (by decide +kernel)
    (fun p => ∃ b : Bool, p = Lead IsaWitness.Forms.Impl.Forms.System.Autia.form.seeIndex [] (Pad b CheckProg))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨true, rfl⟩
        · cases hc2)
    d hcl cs hcs
  obtain ⟨b, hp⟩ := hshape
  rw [hp]
  let k := IsaWitness.Forms.Impl.Forms.System.Autia.form.seeIndex
  let z : State := { sX with regs := Register.SEE.set k sX.regs }
  have hz : z.regs = Register.BTypeCompatible.set (Register.BTypeCompatible.get z.regs)
      (Register.SEE.set k sX.regs) := (btc_self _).symm
  obtain ⟨enabled, -, checked⟩ :=
    call_any r on nt hre k _ hz rfl rfl z.regs.gpr[30] z.regs.SP_EL0
  have e : (Lead k [] (Pad b CheckProg)).run sX = (CheckProg).run z :=
    (show _ = (Pad b CheckProg).run z from rfl).trans
      (pad_run fun _ => no_bti r bt hre k _ hz)
  change BodyOrUp _ ((Lead k [] (Pad b CheckProg)).run sX)
  rw [e, check_eq enabled]
  exact call_body hz checked

private theorem pac_word_body {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (bt : BranchOk s)
    (on : featureAt (seeReset s).regs .FEAT_PAuth = true) (nt : NotTrapped (seeReset s).regs)
    (hw : signWord = w ∨ checkWord = w) {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32}
    (hre : ReachExec (seeReset s) sF sX drawn w) {d : DecodedForm fullInventory}
    {cs : Case d.witness.spec.Fields} (hform : ExecForm Rat fullInventory w sX sExec d cs) :
    BodyOrUp sX.regs ((cs.prog Rat d.fields).run sExec) ∨
    ∃ n u, (cs.prog Rat d.fields).run sExec = .error (.User (.Error_See n)) u := by
  rcases hw with rfl | rfl
  · obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, -, habove, -⟩⟩ := hform
    · obtain ⟨n, z, er, -⟩ := first_pass d hcl cs hcs sExec
      exact .inr ⟨n, z, er⟩
    obtain ⟨n, z0, er, hz0, hm0, ht0⟩ := first_pass d0 hcl0 c0 hc0 sX
    rw [er] at hrun0
    cases hrun0
    rw [hz0, see_get] at habove
    have hshape := above_transfer IsaWitness.Forms.Impl.Forms.System.PaciaHint.form
      IsaWitness.Forms.Impl.Forms.System.PaciaHint.data rfl
      signWord (by decide +kernel) ⟨1#1, 1#1⟩ (by decide +kernel)
      (fun p => ∃ b : Bool, p = Lead IsaWitness.Forms.Impl.Forms.System.PaciaHint.form.seeIndex []
        (if b then Prepare (Pad true SignProg) else SignProg))
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact ⟨false, rfl⟩
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ⟨true, rfl⟩
          · cases hc2)
      d habove cs hcs
    obtain ⟨b, hp⟩ := hshape
    rw [hp]
    let k := IsaWitness.Forms.Impl.Forms.System.PaciaHint.form.seeIndex
    let z : State := { sExec with regs := Register.SEE.set k sExec.regs }
    have zr : z.regs = Register.SEE.set k sX.regs := by
      show Register.SEE.set k sExec.regs = _
      rw [hz0, see_twice]
    have finish : ∀ (y : State) (b' : Bool), y.regs = Register.BTypeCompatible.set b' z.regs →
        y.mem = sX.mem → y.tags = sX.tags → BodyOrUp sX.regs ((SignProg).run y) := by
      intro y b' hy hm ht
      rw [zr] at hy
      obtain ⟨enabled, signed, -⟩ :=
        call_any r on nt hre k b' hy hm ht y.regs.gpr[30] y.regs.SP_EL0
      rw [sign_eq enabled]
      exact call_body hy signed
    left
    cases b
    · exact finish z (Register.BTypeCompatible.get z.regs) (btc_self _).symm hm0 ht0
    · obtain ⟨y, b', go, hy, hm, ht⟩ := prepare_run (Pad true SignProg) z
      have F := finish y b' hy (hm.trans hm0) (ht.trans ht0)
      have e : (Lead k [] (Prepare (Pad true SignProg))).run sExec = (SignProg).run y :=
        (show _ = (Prepare (Pad true SignProg)).run z from rfl).trans
          (go.trans (pad_run fun _ => no_bti r bt hre k b' (zr ▸ hy)))
      change BodyOrUp _ ((Lead k [] (Prepare (Pad true SignProg))).run sExec)
      rw [e]
      exact F
  · obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, hsee, -⟩⟩ := hform
    · exact .inl (check_word_body r bt on nt hre d cs hcl hcs)
    · exfalso
      rcases check_word_body r bt on nt hre d0 c0 hcl0 hc0 with ⟨u, er, -⟩ | ⟨u, er, -⟩
      · rw [er] at hrun0; cases hrun0
      · rw [er] at hrun0; cases hrun0; cases hsee

/-- Both user instructions keep vector access and the low 128 bits of every Z register. -/
theorem pac_cycle_vectors {s t : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (bt : BranchOk s)
    (K : featureAt (seeReset s).regs .FEAT_PAuth = true ∧
         featureAt (seeReset s).regs .FEAT_PACIMP = false ∧
         featureAt (seeReset s).regs .FEAT_PACQARMA3 = true ∧
         IsaWitness.ModelIface.Step.Pac.NotTrapped (seeReset s).regs)
    (hw : 0xD503233F#32 = w ∨ 0xD50323BF#32 = w) (cyc : UserCycle Rat fullInventory s t) :
    (Simd.Enabled s → Simd.Enabled t) ∧ Simd.bank t = Simd.bank s := by
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
    IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨c, acc, f, B⟩ := r.start
  have hend := kit_hend_of (w := w) B.H B.hcs B.hWR B.hRS cyc.1
  have hfw := hfw_of_fetch B.hfetch
  obtain ⟨_, houtC, hnexc, _⟩ := cyc
  cases houtC with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw' : w' = w := hfw w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, hre⟩ := hexec
    have ha := hend sX sExec sMid d cs hform ⟨sF, drawn, hre⟩
    rcases pac_word_body r bt K.1 K.2.2.2 hw hre hform with
        (⟨u, go, k, b, a, v, body⟩ | ⟨u, go, up⟩) | ⟨n, u, go⟩
    · rcases hmid with h | ⟨h, _⟩ <;> rw [go] at h <;> cases h
      have last := ha go
      constructor
      · intro en
        have mid : Simd.Enabled sMid := by
          apply (en.reach B.H hre).transport
          rw [body]
          exact agree_after (by decide +kernel) (by decide +kernel) _ _ _ _ _
        apply mid.transport
        have disjoint : ∀ l ∈ Simd.controls, ∀ y ∈ InstrFrame.endFp,
            y.overlaps l = false := by decide +kernel
        exact fun l hl => last l (disjoint l hl) l (by simp)
      · have hU := userKept_of_endAgree last
        have pre := (IsaWitness.Std.SveV1.prefixView IsaWitness.Export.S4.s4_fetchInstr
          (reachFetchHyp B.H) hre).2.2.2.2.1
        have mid : sMid.regs._Z = sX.regs._Z := by rw [body]; rfl
        funext i
        change (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
        rw [hU.2.2.2.2.2.2 i, mid, pre]
        rfl

    · exfalso
      rcases hmid with h | ⟨h, el⟩ <;> rw [go] at h <;> cases h
      exact up el
    · exfalso
      rcases hmid with h | ⟨h, el⟩ <;> rw [go] at h <;> cases h
end IsaWitness.Release.Export.PacVectors
end
