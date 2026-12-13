/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Outcome

@[expose] public section

/-! # Cycle.S3.Calls: foundational (statements only; text verbatim from the signed-statement
reference set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean (old tree; missing from the refset
-- closure)
namespace IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- A program suffix with no call and no raise other than SEE, UNDEFINED, UNPREDICTABLE: it cannot
take an exception. -/
def Prog.Late (p : Prog) : Prop := p.Calls [] ∧ p.Raises [.undefined, .see, .unpredictable]

end IsaWitness.Std

-- source: IsaWitness/Std/Cycle/Kit/Receipt/Defs/Transport.lean (old tree; missing from the refset
-- closure)
namespace IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- The registers the entry's queries read, as a footprint: PSTATE in full (`nzcv` and every
`PField`), the feature set, the security/routing/translation controls and vector bases, and
`__ThisInstrEnc`. -/
def entryReadLocs : List Loc :=
  [.nzcv] ++
  ([PField.D, .A, .I, .F, .EXLOCK, .PAN, .UAO, .DIT, .TCO, .PM, .PPEND, .BTYPE, .ZA, .SM, .ALLINT,
      .SS, .IL, .EL,
    .nRW, .SP, .Q, .GE, .SSBS, .IT, .J, .T, .E, .M].map .pstate) ++
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_32 .SCR, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR_EL3,
   .bBitVec_64 .GCSCR_EL1, .bBitVec_64 .GCSCR_EL2, .bBitVec_64 .GCSCR_EL3,
   .bBitVec_64 .VBAR_EL1, .bBitVec_64 .VBAR_EL2, .bBitVec_64 .VBAR_EL3,
   .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3, .field .«__ThisInstrEnc»]

end IsaWitness.Std.Exception.Iesb

-- source: IsaWitness/Std/Cycle/Proof/S3TerminalCallStrict/Defs.lean (old tree; missing from the
-- refset closure)
namespace IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- Every register update avoids `R` unless a late suffix follows it; a call either never satisfies
`Term` and keeps the strong mode, or always satisfies `Term` and only late suffixes follow it (a
`Term` call is never mid-program). -/
def Prog.ViewQuietTS (R : List Loc) (Term : ∀ {α : Type}, Call α → Prop) : Prog → Prop
  | .done => True
  | .setRegs _ fp _ k => ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧
      Prog.ViewQuietTS R Term k) ∨ k.Late
  | .bump _ k => Prog.ViewQuietTS R Term k
  | .skip _ k => Prog.ViewQuietTS R Term k
  | .peek _ k => ∀ v, Prog.ViewQuietTS R Term (k v)
  | .choose _ _ k => ∀ v, Prog.ViewQuietTS R Term (k v)
  | .test _ t e => Prog.ViewQuietTS R Term t ∧ Prog.ViewQuietTS R Term e
  | .call c k => ((∀ s, ¬ Term (c s)) ∧ ∀ v, Prog.ViewQuietTS R Term (k v)) ∨ ((∀ s, Term (c s)) ∧ ∀
      v, (k v).Late)
  | .raise _ => True

end IsaWitness.Std

-- source: IsaWitness/Std/Cycle/Proof/S3TakenQ.lean (old tree; missing from the refset closure)
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- Terminal calls of `PartTaken`: `Call.sys (.writePState ..)` (MSR DAIFSet/DAIFClr/DIT/SSBS/TCO;
boss 6940), generic `Call.sys (.read ..)` / `(.write ..)` (MRS/MSR through `Mrs.fullExec`'s last
call; pipeline), and the user system calls `Call.userSys (.read ..)`, `(.write ..)`, `(.msrImm
..)`, `(.keyed ..)` (MRS/MSR NZCV, DAIF, ...; boss bdbf) and `(.hint ..)` (SEVL/BTI/CHKFEAT
write only `ExecW`-frame state; `S3UserSysHint`). Such a call may write entry reads, so it may
only be a form's last call (`Prog.ViewQuietTS`) and its normal results keep only `ExecW`. -/
def PartTakenTerm : ∀ {α : Type}, Call α → Prop
  | _, .sys (.writePState _ _) => True
  | _, .sys (.read _ _ _ _ _ _) => True
  | _, .sys (.write _ _ _ _ _ _) => True
  | _, .userSys (.read _ _) => True
  | _, .userSys (.write _ _) => True
  | _, .userSys (.msrImm _ _ _ _ _) => True
  | _, .userSys (.keyed _ _) => True
  | _, .userSys (.hint _) => True
  | _, _ => False

end IsaWitness.Std.Cycle.Proof
