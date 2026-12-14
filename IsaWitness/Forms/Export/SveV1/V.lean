/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.Inventory
import IsaWitness.Forms.Kit.Frames.Table

public section
namespace IsaWitness.Forms.Impl.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.ModelIface
open IsaWitness.Forms.Kit.Frames.Rules IsaWitness.Forms.Kit.Frames.Heads

private theorem enter (kind : Model.Exception) (code : BitVec 25) (el : BitVec 2) :
    (SveAccess.enterTrap kind code el).FramesOK :=
  .choose fun _ => .choose fun _ => .choose fun _ => .call fun _ => .done

private theorem route (kind : Model.Exception) (code : BitVec 25) (el : BitVec 2) :
    (SveAccess.routeTrap kind code el).FramesOK := by
  unfold SveAccess.routeTrap
  split
  · apply askEL2
    intro b
    cases b
    · exact enter _ _ _
    · exact testRegs (enter _ _ _) (enter _ _ _)
  · exact enter _ _ _

private theorem trap (stream : Bool) (el : BitVec 2) :
    (SveAccess.vectorTrap stream el).FramesOK := by
  cases stream <;> exact route _ _ _

private theorem mode {p : Prog} (s : Bool) (h : p.FramesOK) :
    (SveAccess.checkVectorMode s p).FramesOK := by
  have e3 : (SveAccess.checkVectorEL3 s p).FramesOK := by
    cases s <;>
      simp only [SveAccess.checkVectorEL3, Bool.false_eq_true, ite_false, ite_true]
    · exact testRegs (testRegs undef (trap false _)) (checkEL3 h)
    · exact testRegs (trap true _) (testRegs (fpTrap _) h)
  have e2 : (SveAccess.checkVectorEL2 s p).FramesOK := by
    unfold SveAccess.checkVectorEL2
    apply askEL2
    intro b
    cases b
    · exact e3
    · exact testRegs (trap s _)
        (testRegs (testRegs (fpTrap _) e3) (testRegs (fpTrap _) e3))
  unfold SveAccess.checkVectorMode
  apply bump
  apply askHost
  intro b
  cases b
  · exact testRegs (trap s _) (testRegs (fpTrap _) e2)
  · exact e2

private theorem access {p : Prog} (b : Bool) (h : p.FramesOK) :
    (gate b (EodCases.eodW b (SveAccess.checkSVE p))).FramesOK :=
  testRegs (eodW b (testRegs (mode true h)
    (testRegs (mode true (route _ _ _)) (mode false h)))) (eodW b undef)

private theorem setup {p : Prog} (h : p.FramesOK) :
    (SimdAccess.testRegs SimdAccess.streaming (SimdLength.lengthSetup true p)
      (SimdLength.lengthSetup false p)).FramesOK :=
  testRegs (lengthSetup true h) (lengthSetup false h)

private theorem predStore {n : Nat} (i : Fin 16) (v : BitVec n) :
    (writeP i v).FramesOK := by
  unfold writeP
  apply setup
  unfold storeP
  refine .choose fun _ => .setRegs ?_ .done
  intro _ r
  simp only [Footprint.restore, List.foldl, Loc.copy, Write.updateP]
  congr 1
  apply Vector.ext
  intro j hj
  by_cases he : j = i.val <;> simp [he]

private theorem casesFrames {F : Type} (D : Bool → F → Prog) (see : Int)
    (h : ∀ b x, (D b x).FramesOK) :
    ∀ c ∈ EodCases.cases D see [], ∀ (real : Type) [Model.SailReal real] (x : F),
      (c.prog real x).FramesOK := by
  intro c hc real inst x
  rcases List.mem_cons.mp hc with rfl | hc
  · exact decodePrefix see [] (h false x)
  · rw [List.mem_singleton.mp hc]
    exact decodePrefix see [] (h true x)

private theorem casesShape {F : Type} (D : Bool → F → Prog) (see : Int) :
    ∀ c ∈ EodCases.cases D see [], ∃ b, c.ctx = [.feature .FEAT_BTI b] := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false, rfl⟩
  · rw [List.mem_singleton.mp hc]
    exact ⟨true, rfl⟩

theorem Cntb.framesOk : Cntb.program.Every (·.FramesOK) := by
  apply casesFrames Cntb.body 1346
  intro b x
  exact access b (setup (gprResultProg [1743] x.rd (Cntb.countValue x.imm4 x.pattern)))

theorem Dup.framesOk : Dup.program.Every (·.FramesOK) := by
  apply casesFrames Dup.body 1441
  intro b x
  unfold Dup.body withVL
  apply setup
  refine .peek fun _ => access b ?_
  unfold Dup.finish
  refine .bump (.peek fun _ => .choose fun _ => ?_)
  unfold writeZ
  apply setup
  exact storeWith _ _ _

theorem Ptrue.framesOk : Ptrue.program.Every (·.FramesOK) := by
  apply casesFrames Ptrue.body 1456
  intro b x
  unfold Ptrue.body withVL
  apply setup
  refine .peek fun _ => access b ?_
  unfold Ptrue.finish
  apply setup
  exact .bump (.choose fun _ => predStore _ _)

theorem Whilelo.framesOk : Whilelo.program.Every (·.FramesOK) := by
  apply casesFrames Whilelo.body 1256
  intro b x
  unfold Whilelo.body withVL
  apply setup
  refine .peek fun _ => access b ?_
  unfold Whilelo.finish
  refine .peek fun _ => .peek fun _ => .choose fun _ => .skip ?_
  unfold Whilelo.commit
  exact .setRegs (fun _ _ => rfl) (predStore _ _)

theorem Cntb.shape :
    ∀ c ∈ Cntb.program.cases, ∃ b, c.ctx = [.feature .FEAT_BTI b] :=
  casesShape Cntb.body 1346

theorem Dup.shape :
    ∀ c ∈ Dup.program.cases, ∃ b, c.ctx = [.feature .FEAT_BTI b] :=
  casesShape Dup.body 1441

theorem Ptrue.shape :
    ∀ c ∈ Ptrue.program.cases, ∃ b, c.ctx = [.feature .FEAT_BTI b] :=
  casesShape Ptrue.body 1456

theorem Whilelo.shape :
    ∀ c ∈ Whilelo.program.cases, ∃ b, c.ctx = [.feature .FEAT_BTI b] :=
  casesShape Whilelo.body 1256

end IsaWitness.Forms.Impl.Forms.Sve
