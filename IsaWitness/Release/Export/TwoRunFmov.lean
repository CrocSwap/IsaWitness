/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! FMOV between vector registers, between a vector and a general register, and with a constant, for 32 and 64 bits; not for half precision: which value each
instruction writes, and that the model's program writes it. Facts about Arm alone. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
open TwoRunVectorLane

open ScalarFP
open IsaWitness.Forms.Impl.EodCases IsaWitness.Forms.Impl.SimdReg
open VectorArithmetic

theorem readV_bank (s : State) (n : Fin 32) (w : Nat) (pos : 0 < w) (le : w ≤ 128) :
    readV n w s.regs = (bank s n).extractLsb' 0 w := by
  unfold readV
  rw [IsaWitness.ModelIface.SailEq.extractLsb_eq]
  unfold BitVec.extractLsb
  rw [Nat.sub_zero, show w - 1 + 1 = w by omega]
  rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq]
  change (s.regs._Z[n]).extractLsb' 0 w = ((s.regs._Z[n]).extractLsb' 0 128).extractLsb' 0 w
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj, show j < 128 by omega]

-- Both directions share the same FPCR and merging queries.

def fmovFromG (g : Vector (BitVec 64) 31) (n : BitVec 5) (k : FmovGen.Kind) : BitVec k.fw :=
  ((if n.toNat = 31 then 0 else g[n.toNat]?.getD 0) : BitVec 64).extractLsb' 0 k.fw

def fmovX (v : Bank) (n : BitVec 5) (k : FmovGen.Kind) : BitVec 64 :=
  ((v n.toFin).extractLsb' (match k with | .top => 64 | _ => 0) k.fw).zeroExtend 64

theorem fmovFromG_value (r : Regs) (n : BitVec 5) (k : FmovGen.Kind) :
    Sail.BitVec.castWidth (m := k.fw) (Sail.BitVec.extractLsb (FmovGen.readI k n r) (k.fw-1) 0) =
      fmovFromG r.gpr n k := by
  have h : AddSubShift.rd32 n r = (AddSubShift.rd64 n r).extractLsb' 0 32 := by
    rw [read64_eq]
    unfold AddSubShift.rd32
    split <;> rfl
  cases k <;> first | rfl | skip
  all_goals simp only [FmovGen.readI, h]
  all_goals
    change ((AddSubShift.rd64 n r).extractLsb' 0 32).extractLsb' 0 _ =
      (AddSubShift.rd64 n r).extractLsb' 0 _
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [FmovGen.Kind.fw] at hj ⊢

theorem fmovX_value (s : State) (n : BitVec 5) (k : FmovGen.Kind) :
    Sail.BitVec.zeroExtend (FmovGen.readF k n s.regs) 64 = fmovX (bank s) n k := by
  cases k <;> simp only [FmovGen.readF, fmovX, FmovGen.Kind.fw, Parts.read,
    high_eq, ↓reduceIte, IsaWitness.ModelIface.SailEq.zeroExtend_eq] <;>
    rw [readV_bank _ _ _ (by decide) (by decide)] <;> simp

theorem fmov_toG_program (k : FmovGen.Kind) (d n : BitVec 5) :
    FmovGen.movBody k false d n = Prog.peek (FmovGen.readF k n)
      (fun a => IsaWitness.Forms.Impl.GprResult.prog [] d (fun _ => Sail.BitVec.zeroExtend a 64)) := rfl

theorem fmov_fromG_program (k : FmovGen.Kind) (d n : BitVec 5) :
    FmovGen.movBody k true d n = Prog.peek (FmovGen.readI k n) (fun a =>
      FmovGen.writeF k d (Sail.BitVec.castWidth (Sail.BitVec.extractLsb a (k.fw-1) 0))) := rfl

theorem fmovGen_program (k : FmovGen.Kind) (toF : Bool) (d n : BitVec 5) :
    FmovGen.program k toF d n = IsaWitness.Forms.Impl.SimdAccess.checkFpen (Prog.peek fpcrAt fun fpcr =>
      askMerging (fun _ => fpcr) fun _ =>
        IsaWitness.Forms.Impl.BtiStep.bumps [4196,4197] (FmovGen.movBody k toF d n)) := rfl

theorem fmovGen_single_program (bti : Bool) (d n : BitVec 5) (o : BitVec 1) :
    FmovGen.tail bti ⟨0,0,0,o,n,d⟩ = eodW bti (FmovGen.program .single (o == 1#1) d n) := rfl

theorem fmovGen_double_program (bti : Bool) (d n : BitVec 5) (o : BitVec 1) :
    FmovGen.tail bti ⟨1,1,0,o,n,d⟩ = eodW bti (FmovGen.program .double (o == 1#1) d n) := rfl

theorem fmovGen_top_program (bti : Bool) (d n : BitVec 5) (o : BitVec 1) :
    FmovGen.tail bti ⟨1,2,1,o,n,d⟩ = eodW bti (FmovGen.program .top (o == 1#1) d n) := rfl

theorem fmov_write_low (k : FmovGen.Kind) (low : k ≠ .top) (d : BitVec 5) (a : BitVec k.fw) :
    FmovGen.writeF k d a = writeV d.toFin (fun _ => a) := by
  cases k <;> first | rfl | exact (low rfl).elim

theorem fmov_write_top (d : BitVec 5) (a : BitVec 64) :
    FmovGen.writeF .top d a = writeV d.toFin (fun r => a +++ readV d.toFin 64 r) := rfl

theorem fmovGen_body (real : Type) [SailReal real] [hl : SailReal.Laws real] (bti : Bool) (x : FmovGen.Fields) :
    FmovGen.body real bti x =
      IsaWitness.Forms.Impl.BtiStep.bumps FmovGen.sites (FmovGen.tail bti x) := by
  simp [FmovGen.body, IsaWitness.Std.Case.ofLawful, hl]

/-- The three encodings which need no optional FP16 feature. -/
inductive GWidth where
  | single | double | top

def GWidth.kind : GWidth → FmovGen.Kind
  | .single => .single
  | .double => .double
  | .top => .top

def GWidth.fields (k : GWidth) (toF : Bool) (d n : BitVec 5) : FmovGen.Fields :=
  let o := if toF then 1#1 else 0#1
  match k with
  | .single => ⟨0,0,0,o,n,d⟩
  | .double => ⟨1,1,0,o,n,d⟩
  | .top => ⟨1,2,1,o,n,d⟩

theorem gen_program (real : Type) [SailReal real] [SailReal.Laws real] (k : GWidth) (toF bti : Bool) (d n : BitVec 5) :
    FmovGen.body real bti (k.fields toF d n) =
      IsaWitness.Forms.Impl.BtiStep.bumps FmovGen.sites (eodW bti (FmovGen.program k.kind toF d n)) := by
  rw [fmovGen_body]
  cases k <;> cases toF <;> rfl

def genV (g : Vector (BitVec 64) 31) (v : Bank) (k : GWidth) (d n : BitVec 5) : BitVec 128 :=
  match k with
  | .top => (fmovFromG g n .top) +++ (v d.toFin).extractLsb' 0 64
  | .single => (fmovFromG g n .single).zeroExtend 128
  | .double => (fmovFromG g n .double).zeroExtend 128

/-- In a top-lane transfer, Xn replaces D[1]. D[0] comes from the old destination. -/
theorem genV_lane (g : Vector (BitVec 64) 31) (v : Bank) (d n : BitVec 5) :
    (genV g v .top d n).extractLsb' 0 64 = (v d.toFin).extractLsb' 0 64 ∧
    (genV g v .top d n).extractLsb' 64 64 = fmovFromG g n .top := by
  exact ⟨BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left⟩

theorem genV_top_value (s : State) (d n : BitVec 5) :
    fmovFromG s.regs.gpr n .top +++ readV d.toFin 64 s.regs = genV s.regs.gpr (bank s) .top d n := by
  rw [readV_bank _ _ _ (by decide) (by decide)]
  rfl

theorem fmovX_single_high (v : Bank) (n : BitVec 5) : (fmovX v n .single).extractLsb' 32 32 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [fmovX, FmovGen.Kind.fw, hj]

theorem low_high {n : Nat} (v : BitVec n) (h : n ≤ 64) :
    (v.zeroExtend 128).extractLsb' 64 64 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_of_ge v _ (show n ≤ 64 + j by omega)]

theorem genV_high (g : Vector (BitVec 64) 31) (v : Bank) (k : GWidth) (d n : BitVec 5) (low : k ≠ .top) :
    (genV g v k d n).extractLsb' 64 64 = 0 := by
  cases k
  · exact low_high _ (by decide)
  · exact low_high _ (by decide)
  · contradiction

/-- A prefix may consume choices. Its continuation sees the same registers and memory. -/
def Pass (q p : Prog) : Prop :=
  ∀ s : State, ∃ t : State, p.run s = q.run t ∧ t.regs = s.regs ∧ t.mem = s.mem

namespace Pass
open IsaWitness.Forms.Impl.SimdAccess

theorem refl (p : Prog) : Pass p p := fun s => ⟨s,rfl,rfl,rfl⟩

theorem test {p a b : Prog} {f : Regs → Bool} (ha : Pass p a) (hb : Pass p b) :
    Pass p (testRegs f a b) := by
  intro s
  rw [testRegs, Prog.run_test]
  split
  · exact ha s
  · exact hb s

theorem bump {p a : Prog} {i : Nat} (ha : Pass p a) : Pass p (Prog.bump i a) := by
  intro s
  rw [Prog.run_bump]
  exact ha _

theorem bumps {p a : Prog} {is : List Nat} (ha : Pass p a) :
    Pass p (IsaWitness.Forms.Impl.BtiStep.bumps is a) := by
  intro s
  change ∃ t : State, (BtiStep.bumps is a).run s = _ ∧ _ ∧ _
  rw [BtiStep.run_bumps]
  obtain ⟨t,e,r,m⟩ := ha (BtiStep.bumpsState is s)
  exact ⟨t,e,r.trans (BtiStep.bumpsState_regs _ _),m.trans (bumpsMem _ _)⟩

theorem el2 {p : Prog} {k : Bool → Prog} (h : ∀ b, Pass p (k b)) : Pass p (askEL2 k) := by
  unfold askEL2
  repeat' first | exact h _ | apply test | apply bump | apply bumps

theorem host {p : Prog} {k : Bool → Prog} (h : ∀ b, Pass p (k b)) : Pass p (askHost k) := by
  unfold askHost
  dsimp only
  repeat' first | exact h _ | apply test | apply bump | apply bumps | apply el2; intro b; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]

theorem full {p : Prog} {k : Bool → Prog} (h : ∀ b, Pass p (k b)) : Pass p (askFullA64 k) := by
  unfold askFullA64
  dsimp only
  apply test _ (h false)
  apply host
  intro b
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · apply test _ (h false)
    apply el2
    intro c
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> repeat' first | exact h _ | apply test
  · apply el2
    intro c
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> repeat' first | exact h _ | apply test

theorem merge (p : Prog) (fpcr : Regs → BitVec 64) : Pass p (askMerging fpcr fun _ => p) := by
  unfold askMerging
  exact test (full fun _ => test (refl p) (refl p)) (test (refl p) (refl p))

end Pass

theorem gen_run (k : FmovGen.Kind) (toF : Bool) (d n : BitVec 5) (s : State) (h : FPAccess s.regs) :
    ∃ t : State, (FmovGen.program k toF d n).run s = (FmovGen.movBody k toF d n).run t ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  rw [fmovGen_program]
  obtain ⟨u,e,r,m⟩ := checkFpen (Prog.peek fpcrAt fun fpcr =>
    askMerging (fun _ => fpcr) fun _ => IsaWitness.Forms.Impl.BtiStep.bumps [4196,4197] (FmovGen.movBody k toF d n)) s h
  change ∃ t : State, (SimdAccess.checkFpen _).run s = _ ∧ _ ∧ _
  rw [e, Prog.run_peek]
  obtain ⟨v,ev,rv,mv⟩ := Pass.merge (IsaWitness.Forms.Impl.BtiStep.bumps [4196,4197] (FmovGen.movBody k toF d n)) (fun _ => fpcrAt u.regs) u
  obtain ⟨t,et,rt,mt⟩ := Pass.bumps (is := [4196,4197]) (Pass.refl (FmovGen.movBody k toF d n)) v
  exact ⟨t, ev.trans et, rt.trans (rv.trans r), mt.trans (mv.trans m)⟩

inductive Precision where
  | single | double

def Precision.fmt : Precision → ScalarFP.Format
  | .single => .single
  | .double => .double

def Precision.ftype : Precision → BitVec 2
  | .single => 0
  | .double => 1

def constV (p : Precision) (imm : BitVec 8) : BitVec 128 :=
  (Move.expand p.fmt imm).zeroExtend 128

theorem const_program (p : Precision) (bti : Bool) (d : BitVec 5) (imm : BitVec 8) :
    FmovImm.body bti ⟨p.ftype,imm,d⟩ = eodW bti (IsaWitness.Forms.Impl.SimdAccess.checkFpen
      (writeV d.toFin (Move.value p.fmt (.immediate imm)))) := by
  cases p <;> rfl

theorem constV_value (p : Precision) (imm : BitVec 8) (r : Regs) :
    (Move.value p.fmt (.immediate imm) r).zeroExtend 128 = constV p imm := rfl

theorem constV_high (p : Precision) (imm : BitVec 8) :
    (constV p imm).extractLsb' 64 64 = 0 := by
  apply low_high
  cases p <;> decide

def fmovV (v : Bank) (n : BitVec 5) (fmt : ScalarFP.Format) :=
  ((v n.toFin).extractLsb' 0 fmt.bits).zeroExtend 128

theorem fmovV_value (s : State) (n : BitVec 5) (fmt : ScalarFP.Format) :
    IsaWitness.Forms.Impl.VectorLanes.insert (0#128) 0 fmt.bits (readV n.toFin fmt.bits s.regs) =
      fmovV (bank s) n fmt := by
  rw [readV_bank _ _ _ (by cases fmt <;> decide) (by cases fmt <;> decide)]
  unfold fmovV
  generalize (bank s n.toFin).extractLsb' 0 fmt.bits = a
  rw [put _ _ _ (by cases fmt <;> decide)]
  cases fmt <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
    simp [ScalarFP.Format.bits, IsaWitness.ModelIface.SailEq.updateSubrange'_eq, hj]

theorem fmov_single_program (bti : Bool) (d n : BitVec 5) :
    Fmov.body bti ⟨0, n, d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps [4108] (eodW bti (IsaWitness.Forms.Impl.SimdAccess.checkFpen
        (Prog.peek (readV n.toFin 32) (ScalarFP.finish .single d.toFin 0)))) := rfl

theorem fmov_double_program (bti : Bool) (d n : BitVec 5) :
    Fmov.body bti ⟨1, n, d⟩ =
      IsaWitness.Forms.Impl.BtiStep.bumps [4108] (eodW bti (IsaWitness.Forms.Impl.SimdAccess.checkFpen
        (Prog.peek (readV n.toFin 64) (ScalarFP.finish .double d.toFin 0)))) := rfl

theorem copy_program (p : Precision) (bti : Bool) (d n : BitVec 5) :
    Fmov.body bti ⟨p.ftype,n,d⟩ = IsaWitness.Forms.Impl.BtiStep.bumps [4108]
      (eodW bti (IsaWitness.Forms.Impl.SimdAccess.checkFpen
        (Prog.peek (readV n.toFin p.fmt.bits) (ScalarFP.finish p.fmt d.toFin 0)))) := by
  cases p <;> rfl

theorem fmovV_high (v : Bank) (n : BitVec 5) (fmt : ScalarFP.Format) :
    (fmovV v n fmt).extractLsb' 64 64 = 0 := by
  apply low_high
  cases fmt <;> decide

open VectorLogical

/-- The classifier gives FMOV 2S and 4S to Movi. Its mode is 15. -/
def vecS (x : Movi.Fields) : BitVec 128 :=
  (Imm.repeatImm (Movi.wide x) (Movi.immediate x)).zeroExtend 128

theorem vecS_op (x : Movi.Fields) (op : Movi.op x = 0) (mode : Movi.cmode x = 15) :
    Movi.option x = some .ImmediateOp_MOVI := by
  rw [Movi.option, op, mode]
  rfl

theorem vecS_value (x : Movi.Fields) (op : Movi.op x = 0) (mode : Movi.cmode x = 15) (r : Regs) :
    (Movi.value x r).zeroExtend 128 = vecS x := by
  simp only [Movi.value, Movi.kind, vecS_op x op mode, Option.getD_some, Imm.arithmetic, vecS]

theorem vecS_high (x : Movi.Fields) (h : Movi.wide x = false) :
    (vecS x).extractLsb' 64 64 = 0 := by
  unfold vecS
  apply low_high
  rw [h]
  decide

def packedS (a : BitVec 8) : BitVec 32 :=
  let sign := BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access a 7])
  let e := BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access a 6])
  sign +++ (~~~e) +++ Sail.BitVec.replicateBits e 5 +++ Sail.BitVec.extractLsb a 5 0 +++ 0#19

theorem packedS_eq (a : BitVec 8) : expanded 0 15 a = BitVec.replicate 2 (packedS a) := by rfl

theorem vecS_lane (x : Movi.Fields) (op : Movi.op x = 0) (mode : Movi.cmode x = 15) (i : Nat)
    (hi : i < (if Movi.wide x then 4 else 2)) :
    (vecS x).extractLsb' (32 * i) 32 = packedS (Movi.byte x) := by
  unfold vecS Movi.immediate
  rw [op, mode, packedS_eq]
  generalize packedS _ = a
  generalize Movi.wide x = b at *
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi
  · change ((BitVec.replicate 1 (BitVec.replicate 2 a)).zeroExtend 128).extractLsb' _ 32 = a
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_replicate]
    simp [hj, show 32 * i + j < 64 by omega, show 32 * i + j < 128 by omega, show (32 * i + j) % 64 < 64 by omega, show (32 * i + j) % 64 % 32 = j by omega]
  · change ((BitVec.replicate 2 (BitVec.replicate 2 a)).zeroExtend 128).extractLsb' _ 32 = a
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_replicate]
    simp [hj, show 32 * i + j < 128 by omega, show (32 * i + j) % 64 < 64 by omega, show (32 * i + j) % 64 % 32 = j by omega]

/-- The classifier gives FMOV 2D to BicImm. Mode 15 selects a move. -/
def vecD (x : BicImm.Fields) : BitVec 128 :=
  (Imm.repeatImm (BicImm.wide x) (BicImm.immediate x)).zeroExtend 128

theorem vecD_op (x : BicImm.Fields) (q : x.q = 1) (mode : BicImm.cmode x = 15) :
    BicImm.option x = some .ImmediateOp_MOVI := by
  rw [BicImm.option, mode, q]
  rfl

theorem vecD_program (x : BicImm.Fields) (q : x.q = 1) (mode : BicImm.cmode x = 15) :
    BicImm.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog Imm.execSites x.rd.toFin (BicImm.value x) := by
  simp only [BicImm.exec, vecD_op x q mode, Option.isSome_some, ↓reduceIte]
  rfl

theorem vecD_value (x : BicImm.Fields) (q : x.q = 1) (mode : BicImm.cmode x = 15) (r : Regs) :
    (BicImm.value x r).zeroExtend 128 = vecD x := by
  simp only [BicImm.value, BicImm.kind, vecD_op x q mode, Option.getD_some, Imm.arithmetic, vecD]

theorem vecD_lane (x : BicImm.Fields) (q : x.q = 1) (mode : BicImm.cmode x = 15)
    (i : Nat) (hi : i < 2) :
    (vecD x).extractLsb' (64 * i) 64 = expanded 1 15 (BicImm.byte x) := by
  unfold vecD BicImm.immediate BicImm.wide BicImm.op
  rw [mode, q]
  generalize expanded _ _ _ = a
  change ((BitVec.replicate 2 a).zeroExtend 128).extractLsb' _ 64 = a
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_replicate]
  simp [hj, show 64 * i + j < 128 by omega, show (64 * i + j) % 64 = j by omega]

end IsaWitness.Release.Export.TwoRunSimdSteps
end
