module
public import IsaWitness.ModelIface.Summary.Rel.Rules
@[expose] public section
/-!
# ModelIface Summary: relational register facts (private)

`RegReads` and `RegSetAgree` for every register reference, proved once per register kind (over the
bank key), never per register. Named fields are `rfl` at the use site.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
namespace IsaWitness.ModelIface.Summary.Rel
set_option autoImplicit false
open IsaWitness.ModelIface

theorem notOutside_single (l : Loc) : ¬ OutsideMask (maskOf [l]) l := by
  unfold OutsideMask maskOf
  simp only [List.foldr, Nat.zero_or, Nat.and_self, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)

theorem reads_of_copy {α : Type} {r : RegisterRef Regs α} (l : Loc)
    (h : ∀ a b, r.get (l.copy a b) = r.get a) : RegReads r [l] := by
  intro a b hab
  have e : l.copy a b = b := hab l (notOutside_single l) l (List.mem_singleton_self _)
  calc r.get a = r.get (l.copy a b) := (h a b).symm
    _ = r.get b := by rw [e]

theorem setAgree_of {α : Type} {r : RegisterRef Regs α} (l : Loc)
    (h : ∀ v a b, l.copy (r.set v a) (r.set v b) = r.set v b) : RegSetAgree r [l] := by
  intro v a b l' hl
  rw [List.mem_singleton] at hl
  subst hl
  exact h v a b

/-- A GPR read is carried by its own location. -/
theorem reads_gpr (i : Nat) (h : i < 31) :
    RegReads (ArmFull.Regs.ref_gpr i h) [Loc.gpr ⟨i, h⟩] :=
  reads_of_copy _ fun _ _ => by
    simp only [Loc.copy, ArmFull.Regs.ref_gpr, Fin.getElem_fin, Vector.getElem_set_self]

/-- A GPR write fixes its own location whatever the old state. -/
theorem setAgree_gpr (i : Nat) (h : i < 31) :
    RegSetAgree (ArmFull.Regs.ref_gpr i h) [Loc.gpr ⟨i, h⟩] :=
  setAgree_of _ fun _ _ _ => by
    simp only [Loc.copy, ArmFull.Regs.ref_gpr, Fin.getElem_fin, Vector.getElem_set_self,
      Vector.set_set]

/-- A bank location's copy, read or written through its own reference (`RegMap` lemmas). -/
macro "bank_rel" : tactic =>
  `(tactic| simp [Loc.copy, RegMap.set_same, RegMap.set_set_same])

theorem reads_bBitVec_32 (k : Bank_BitVec_32) :
    RegReads (Regs.ref_BitVec_32 k) [.bBitVec_32 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBitVec_32 (k : Bank_BitVec_32) :
    RegSetAgree (Regs.ref_BitVec_32 k) [.bBitVec_32 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bVector_BitVec_32_16 (k : Bank_Vector_BitVec_32_16) :
    RegReads (Regs.ref_Vector_BitVec_32_16 k) [.bVector_BitVec_32_16 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bVector_BitVec_32_16 (k : Bank_Vector_BitVec_32_16) :
    RegSetAgree (Regs.ref_Vector_BitVec_32_16 k) [.bVector_BitVec_32_16 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bVector_BitVec_32_4 (k : Bank_Vector_BitVec_32_4) :
    RegReads (Regs.ref_Vector_BitVec_32_4 k) [.bVector_BitVec_32_4 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bVector_BitVec_32_4 (k : Bank_Vector_BitVec_32_4) :
    RegSetAgree (Regs.ref_Vector_BitVec_32_4 k) [.bVector_BitVec_32_4 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bVector_BitVec_64_32 (k : Bank_Vector_BitVec_64_32) :
    RegReads (Regs.ref_Vector_BitVec_64_32 k) [.bVector_BitVec_64_32 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bVector_BitVec_64_32 (k : Bank_Vector_BitVec_64_32) :
    RegSetAgree (Regs.ref_Vector_BitVec_64_32 k) [.bVector_BitVec_64_32 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bBitVec_64 (k : Bank_BitVec_64) :
    RegReads (Regs.ref_BitVec_64 k) [.bBitVec_64 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBitVec_64 (k : Bank_BitVec_64) :
    RegSetAgree (Regs.ref_BitVec_64 k) [.bBitVec_64 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bVector_BitVec_64_16 (k : Bank_Vector_BitVec_64_16) :
    RegReads (Regs.ref_Vector_BitVec_64_16 k) [.bVector_BitVec_64_16 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bVector_BitVec_64_16 (k : Bank_Vector_BitVec_64_16) :
    RegSetAgree (Regs.ref_Vector_BitVec_64_16 k) [.bVector_BitVec_64_16 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bVector_BitVec_64_4 (k : Bank_Vector_BitVec_64_4) :
    RegReads (Regs.ref_Vector_BitVec_64_4 k) [.bVector_BitVec_64_4 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bVector_BitVec_64_4 (k : Bank_Vector_BitVec_64_4) :
    RegSetAgree (Regs.ref_Vector_BitVec_64_4 k) [.bVector_BitVec_64_4 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bVector_BitVec_32_31 (k : Bank_Vector_BitVec_32_31) :
    RegReads (Regs.ref_Vector_BitVec_32_31 k) [.bVector_BitVec_32_31 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bVector_BitVec_32_31 (k : Bank_Vector_BitVec_32_31) :
    RegSetAgree (Regs.ref_Vector_BitVec_32_31 k) [.bVector_BitVec_32_31 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bBool (k : Bank_Bool) :
    RegReads (Regs.ref_Bool k) [.bBool k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBool (k : Bank_Bool) :
    RegSetAgree (Regs.ref_Bool k) [.bBool k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bInt (k : Bank_Int) :
    RegReads (Regs.ref_Int k) [.bInt k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bInt (k : Bank_Int) :
    RegSetAgree (Regs.ref_Int k) [.bInt k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bBitVec_1 (k : Bank_BitVec_1) :
    RegReads (Regs.ref_BitVec_1 k) [.bBitVec_1 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBitVec_1 (k : Bank_BitVec_1) :
    RegSetAgree (Regs.ref_BitVec_1 k) [.bBitVec_1 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bBitVec_56 (k : Bank_BitVec_56) :
    RegReads (Regs.ref_BitVec_56 k) [.bBitVec_56 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBitVec_56 (k : Bank_BitVec_56) :
    RegSetAgree (Regs.ref_BitVec_56 k) [.bBitVec_56 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bBitVec_16 (k : Bank_BitVec_16) :
    RegReads (Regs.ref_BitVec_16 k) [.bBitVec_16 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBitVec_16 (k : Bank_BitVec_16) :
    RegSetAgree (Regs.ref_BitVec_16 k) [.bBitVec_16 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bBitVec_4 (k : Bank_BitVec_4) :
    RegReads (Regs.ref_BitVec_4 k) [.bBitVec_4 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBitVec_4 (k : Bank_BitVec_4) :
    RegSetAgree (Regs.ref_BitVec_4 k) [.bBitVec_4 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bBitVec_128 (k : Bank_BitVec_128) :
    RegReads (Regs.ref_BitVec_128 k) [.bBitVec_128 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBitVec_128 (k : Bank_BitVec_128) :
    RegSetAgree (Regs.ref_BitVec_128 k) [.bBitVec_128 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bVector_Bool_32 (k : Bank_Vector_Bool_32) :
    RegReads (Regs.ref_Vector_Bool_32 k) [.bVector_Bool_32 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bVector_Bool_32 (k : Bank_Vector_Bool_32) :
    RegSetAgree (Regs.ref_Vector_Bool_32 k) [.bVector_Bool_32 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bVector_BitVec_64_64 (k : Bank_Vector_BitVec_64_64) :
    RegReads (Regs.ref_Vector_BitVec_64_64 k) [.bVector_BitVec_64_64 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bVector_BitVec_64_64 (k : Bank_Vector_BitVec_64_64) :
    RegSetAgree (Regs.ref_Vector_BitVec_64_64 k) [.bVector_BitVec_64_64 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bOption_InterruptID (k : Bank_Option_InterruptID) :
    RegReads (Regs.ref_Option_InterruptID k) [.bOption_InterruptID k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bOption_InterruptID (k : Bank_Option_InterruptID) :
    RegSetAgree (Regs.ref_Option_InterruptID k) [.bOption_InterruptID k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bBitVec_8 (k : Bank_BitVec_8) :
    RegReads (Regs.ref_BitVec_8 k) [.bBitVec_8 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBitVec_8 (k : Bank_BitVec_8) :
    RegSetAgree (Regs.ref_BitVec_8 k) [.bBitVec_8 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bBitVec_2 (k : Bank_BitVec_2) :
    RegReads (Regs.ref_BitVec_2 k) [.bBitVec_2 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bBitVec_2 (k : Bank_BitVec_2) :
    RegSetAgree (Regs.ref_BitVec_2 k) [.bBitVec_2 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bVector_BitVec_64_7 (k : Bank_Vector_BitVec_64_7) :
    RegReads (Regs.ref_Vector_BitVec_64_7 k) [.bVector_BitVec_64_7 k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bVector_BitVec_64_7 (k : Bank_Vector_BitVec_64_7) :
    RegSetAgree (Regs.ref_Vector_BitVec_64_7 k) [.bVector_BitVec_64_7 k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

theorem reads_bSignal (k : Bank_Signal) :
    RegReads (Regs.ref_Signal k) [.bSignal k] :=
  reads_of_copy _ fun _ _ => by bank_rel
theorem setAgree_bSignal (k : Bank_Signal) :
    RegSetAgree (Regs.ref_Signal k) [.bSignal k] :=
  setAgree_of _ fun _ _ _ => by bank_rel

/-! ## Whole-register reads -/

/-- The locations of `PSTATE`, in the summarizer's order (`regLocs`). -/
def pstateLocs : List Loc :=
  [.nzcv, .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .EXLOCK, .pstate .PAN,
   .pstate .UAO, .pstate .DIT, .pstate .TCO, .pstate .PM, .pstate .PPEND, .pstate .BTYPE,
   .pstate .ZA, .pstate .SM, .pstate .ALLINT, .pstate .SS, .pstate .IL, .pstate .EL,
   .pstate .nRW, .pstate .SP, .pstate .Q, .pstate .GE, .pstate .SSBS, .pstate .IT, .pstate .J,
   .pstate .T, .pstate .E, .pstate .M]

/-- Agreement on all `PSTATE` locations gives equal `PSTATE`. Proved once. -/
theorem reads_PSTATE : RegReads ArmFull.Register.PSTATE pstateLocs := by
  intro a b h
  have en := h .nzcv (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eD := h (.pstate .D) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eA := h (.pstate .A) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eI := h (.pstate .I) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eF := h (.pstate .F) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eEXLOCK := h (.pstate .EXLOCK) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have ePAN := h (.pstate .PAN) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eUAO := h (.pstate .UAO) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eDIT := h (.pstate .DIT) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eTCO := h (.pstate .TCO) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have ePM := h (.pstate .PM) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have ePPEND := h (.pstate .PPEND) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eBTYPE := h (.pstate .BTYPE) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eZA := h (.pstate .ZA) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eSM := h (.pstate .SM) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eALLINT := h (.pstate .ALLINT) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eSS := h (.pstate .SS) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eIL := h (.pstate .IL) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eEL := h (.pstate .EL) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have enRW := h (.pstate .nRW) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eSP := h (.pstate .SP) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eQ := h (.pstate .Q) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eGE := h (.pstate .GE) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eSSBS := h (.pstate .SSBS) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eIT := h (.pstate .IT) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eJ := h (.pstate .J) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eT := h (.pstate .T) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eE := h (.pstate .E) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have eM := h (.pstate .M) (by unfold OutsideMask; decide) _
    (List.mem_singleton_self _)
  have hN : a.PSTATE.N = b.PSTATE.N :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.N) en; exact h'
  have hZ : a.PSTATE.Z = b.PSTATE.Z :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.Z) en; exact h'
  have hC : a.PSTATE.C = b.PSTATE.C :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.C) en; exact h'
  have hV : a.PSTATE.V = b.PSTATE.V :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.V) en; exact h'
  have hD : a.PSTATE.D = b.PSTATE.D :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.D) eD; exact h'
  have hA : a.PSTATE.A = b.PSTATE.A :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.A) eA; exact h'
  have hI : a.PSTATE.I = b.PSTATE.I :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.I) eI; exact h'
  have hF : a.PSTATE.F = b.PSTATE.F :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.F) eF; exact h'
  have hEXLOCK : a.PSTATE.EXLOCK = b.PSTATE.EXLOCK :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.EXLOCK) eEXLOCK; exact h'
  have hPAN : a.PSTATE.PAN = b.PSTATE.PAN :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.PAN) ePAN; exact h'
  have hUAO : a.PSTATE.UAO = b.PSTATE.UAO :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.UAO) eUAO; exact h'
  have hDIT : a.PSTATE.DIT = b.PSTATE.DIT :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.DIT) eDIT; exact h'
  have hTCO : a.PSTATE.TCO = b.PSTATE.TCO :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.TCO) eTCO; exact h'
  have hPM : a.PSTATE.PM = b.PSTATE.PM :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.PM) ePM; exact h'
  have hPPEND : a.PSTATE.PPEND = b.PSTATE.PPEND :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.PPEND) ePPEND; exact h'
  have hBTYPE : a.PSTATE.BTYPE = b.PSTATE.BTYPE :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.BTYPE) eBTYPE; exact h'
  have hZA : a.PSTATE.ZA = b.PSTATE.ZA :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.ZA) eZA; exact h'
  have hSM : a.PSTATE.SM = b.PSTATE.SM :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.SM) eSM; exact h'
  have hALLINT : a.PSTATE.ALLINT = b.PSTATE.ALLINT :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.ALLINT) eALLINT; exact h'
  have hSS : a.PSTATE.SS = b.PSTATE.SS :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.SS) eSS; exact h'
  have hIL : a.PSTATE.IL = b.PSTATE.IL :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.IL) eIL; exact h'
  have hEL : a.PSTATE.EL = b.PSTATE.EL :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.EL) eEL; exact h'
  have hnRW : a.PSTATE.nRW = b.PSTATE.nRW :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.nRW) enRW; exact h'
  have hSP : a.PSTATE.SP = b.PSTATE.SP :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.SP) eSP; exact h'
  have hQ : a.PSTATE.Q = b.PSTATE.Q :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.Q) eQ; exact h'
  have hGE : a.PSTATE.GE = b.PSTATE.GE :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.GE) eGE; exact h'
  have hSSBS : a.PSTATE.SSBS = b.PSTATE.SSBS :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.SSBS) eSSBS; exact h'
  have hIT : a.PSTATE.IT = b.PSTATE.IT :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.IT) eIT; exact h'
  have hJ : a.PSTATE.J = b.PSTATE.J :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.J) eJ; exact h'
  have hT : a.PSTATE.T = b.PSTATE.T :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.T) eT; exact h'
  have hE : a.PSTATE.E = b.PSTATE.E :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.E) eE; exact h'
  have hM : a.PSTATE.M = b.PSTATE.M :=
    by have h' := congrArg (fun r : Regs => r.PSTATE.M) eM; exact h'
  show a.PSTATE = b.PSTATE
  calc a.PSTATE = ⟨a.PSTATE.N, a.PSTATE.Z, a.PSTATE.C, a.PSTATE.V, a.PSTATE.D, a.PSTATE.A,
      a.PSTATE.I, a.PSTATE.F, a.PSTATE.EXLOCK, a.PSTATE.PAN, a.PSTATE.UAO, a.PSTATE.DIT,
      a.PSTATE.TCO, a.PSTATE.PM, a.PSTATE.PPEND, a.PSTATE.BTYPE, a.PSTATE.ZA, a.PSTATE.SM,
      a.PSTATE.ALLINT, a.PSTATE.SS, a.PSTATE.IL, a.PSTATE.EL, a.PSTATE.nRW, a.PSTATE.SP,
      a.PSTATE.Q, a.PSTATE.GE, a.PSTATE.SSBS, a.PSTATE.IT, a.PSTATE.J, a.PSTATE.T, a.PSTATE.E,
      a.PSTATE.M⟩ := rfl
    _ = ⟨b.PSTATE.N, b.PSTATE.Z, b.PSTATE.C, b.PSTATE.V, b.PSTATE.D, b.PSTATE.A, b.PSTATE.I,
      b.PSTATE.F, b.PSTATE.EXLOCK, b.PSTATE.PAN, b.PSTATE.UAO, b.PSTATE.DIT, b.PSTATE.TCO,
      b.PSTATE.PM, b.PSTATE.PPEND, b.PSTATE.BTYPE, b.PSTATE.ZA, b.PSTATE.SM, b.PSTATE.ALLINT,
      b.PSTATE.SS, b.PSTATE.IL, b.PSTATE.EL, b.PSTATE.nRW, b.PSTATE.SP, b.PSTATE.Q,
      b.PSTATE.GE, b.PSTATE.SSBS, b.PSTATE.IT, b.PSTATE.J, b.PSTATE.T, b.PSTATE.E, b.PSTATE.M⟩ := by
      rw [hN, hZ, hC, hV, hD, hA, hI, hF, hEXLOCK, hPAN, hUAO, hDIT, hTCO, hPM, hPPEND, hBTYPE,
        hZA, hSM, hALLINT, hSS, hIL, hEL, hnRW, hSP, hQ, hGE, hSSBS, hIT, hJ, hT, hE, hM]
    _ = b.PSTATE := rfl

/-- A `PSTATE` write: every `PSTATE` location of the result comes from the written value. -/
theorem setAgree_PSTATE : RegSetAgree ArmFull.Register.PSTATE pstateLocs := by
  intro v a b l hl
  simp only [pstateLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hl
  all_goals rfl

/-! ## Vector registers (`_Z`, `_P`): one location per element -/

theorem maskOf_cons (x : Loc) (xs : List Loc) :
    maskOf (x :: xs) = maskOf xs ||| (1 <<< x.bit) := rfl

theorem testBit_maskOf {l : Loc} : ∀ {ls : List Loc}, l ∈ ls → (maskOf ls).testBit l.bit = true
  | [], h => nomatch h
  | x :: xs, h => by
    rw [maskOf_cons, Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl | h'
    · simp [Nat.testBit_shiftLeft]
    · simp [testBit_maskOf h']

/-- A listed location lies inside the list's mask. -/
theorem notOutside_mem {l : Loc} {ls : List Loc} (h : l ∈ ls) : ¬ OutsideMask (maskOf ls) l := by
  intro h0
  have := congrArg (fun m => m.testBit l.bit) h0
  simp [Nat.testBit_and, testBit_maskOf h, Nat.testBit_shiftLeft] at this

/-- The locations of `_Z` (the summarizer's `regLocs` order). -/
def zLocs : List Loc := (List.finRange 32).map Loc.z

/-- The locations of `_P`. -/
def pLocs : List Loc := (List.finRange 16).map Loc.p

theorem reads_Z : RegReads ArmFull.Register._Z zLocs := by
  intro a b h
  show a._Z = b._Z
  apply Vector.ext
  intro i hi
  have e := h (.z ⟨i, hi⟩) (notOutside_mem (by simp [zLocs])) _ (List.mem_singleton_self _)
  have := congrArg (fun r : Regs => r._Z[i]) e
  simpa [Loc.copy] using this

theorem reads_P : RegReads ArmFull.Register._P pLocs := by
  intro a b h
  show a._P = b._P
  apply Vector.ext
  intro i hi
  have e := h (.p ⟨i, hi⟩) (notOutside_mem (by simp [pLocs])) _ (List.mem_singleton_self _)
  have := congrArg (fun r : Regs => r._P[i]) e
  simpa [Loc.copy] using this

theorem setAgree_Z : RegSetAgree ArmFull.Register._Z zLocs := by
  intro v a b l hl
  simp only [zLocs, List.mem_map] at hl
  obtain ⟨i, -, rfl⟩ := hl
  simp [Loc.copy, ArmFull.Register._Z]

theorem setAgree_P : RegSetAgree ArmFull.Register._P pLocs := by
  intro v a b l hl
  simp only [pLocs, List.mem_map] at hl
  obtain ⟨i, -, rfl⟩ := hl
  simp [Loc.copy, ArmFull.Register._P]

/-! ## Closed-V rows (D652): one mask check against `R` serves every bit-closed `V ⊇ R` -/

theorem testBit_maskOf_of {b : Nat} : ∀ {ls : List Loc}, (maskOf ls).testBit b = true →
    ∃ l ∈ ls, l.bit = b
  | [], h => by simp [maskOf] at h
  | x :: xs, h => by
    rw [maskOf_cons, Nat.testBit_or] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨l, hl, e⟩ := testBit_maskOf_of h
      exact ⟨l, List.mem_cons_of_mem _ hl, e⟩
    · refine ⟨x, List.mem_cons_self .., ?_⟩
      simp only [Nat.testBit_shiftLeft] at h
      obtain ⟨hle, h1⟩ := by simpa using h
      match hn : b - x.bit with
      | 0 => omega
      | n + 1 => rw [hn, Nat.testBit_succ] at h1; simp at h1

/-- A sublist's mask lies inside the list's mask. -/
theorem maskOf_mono {R V : List Loc} (h : ∀ l ∈ R, l ∈ V) : maskOf R &&& maskOf V = maskOf R := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_and]
  cases hb : (maskOf R).testBit b
  · simp
  · obtain ⟨l, hl, rfl⟩ := testBit_maskOf_of hb
    simp [testBit_maskOf (h l hl)]

theorem mask_le_trans {a r v : Nat} (h1 : a &&& r = a) (h2 : r &&& v = r) : a &&& v = a := by
  rw [← h1, Nat.and_assoc, h2]

/-- The closed-V row from the function's relational summary: the reads fit `R` (one decide), so
for every bit-closed `V ⊇ R` the bridge applies. -/
theorem rowClosed_of (L : FLaws) {σ : FnSummary} {α : Type} (m : SailM α) (R : List Loc)
    (hσ : σ.WF) (h : RespectsRel σ m) (hr : maskOf σ.reads &&& maskOf R = maskOf σ.reads) :
    ∀ V : List Loc, (∀ l ∈ R, l ∈ V) → BitClosed V → Row V m :=
  fun V hRV hV => row_of L m V hσ h hV (mask_le_trans hr (maskOf_mono hRV))

end IsaWitness.ModelIface.Summary.Rel
