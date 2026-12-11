module
public import IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
import all IsaWitness.Std.Cycle.Proof.S3PartTakenCensus
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

/-! # The census call condition under the model-defect scope (decision 167)

`PartTakenQ (.defect _) = False`. The defect call `ldxpOverlap128` is reachable: LDXP/LDAXP with a 64-bit pair,
`Rt = Rt2`, and `Unpredictable_LDPOVERLAP` resolved to UNKNOWN. So `CallArgs PartTakenQ` is false for those two forms.
The same holds for the IMPDEF `SYS`/`SYSL`/`SYSP` space (decision 173, `SysImpScope`).
The census is therefore stated at `CensusQ u c := NoDefectQ u c → PartTakenQ u c`. The land scope excludes
`.defect` calls (`CallScopeQ (.defect _) = False`), and `NoDefectQ` is the part of that scope the census can name
without importing the land modules. Every form whose census proof is at `PartTakenQ` lifts through
`censusOK2_ofPartTakenQ`. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof

/-- The IMPLEMENTATION DEFINED system-instruction space (op0 = 01, CRn = C11/C15) is out of scope (decision 173):
`accessCheck` does not reject it at EL0, so `SYS`/`SYSL`/`SYSP` reach `.sys` calls outside `SysImpOut`. -/
@[expose] public def SysImpScope : SysOp → Prop
  | .instr op0 _ crn _ _ _ => SysImpOut op0 crn
  | .instrR op0 _ crn _ _ _ => SysImpOut op0 crn
  | .instr128 op0 _ crn _ _ _ _ => SysImpOut op0 crn
  | .read128 op0 _ crn _ _ _ _ => SysImpOut op0 crn
  | .write128 op0 _ crn _ _ _ _ => SysImpOut op0 crn
  | _ => True

/-- A call outside the census exclusions: not a modelled model defect (decision 167), and not an IMPDEF system
instruction (decision 173). -/
@[expose] public def NoDefectQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, _, .defect _ => False
  | _, _, .sys op => SysImpScope op
  | _, _, _ => True

/-- The census call condition: `PartTakenQ` at every call that is not a modelled model defect. -/
@[expose] public def CensusQ {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  NoDefectQ u c → PartTakenQ u c

/-- `CallArgs` is monotone in the call condition. -/
public theorem Prog.CallArgs.monoQD {Q P : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    (h : ∀ {α : Type} (u : IsaWitness.Std.State) (c : Call α), Q u c → P u c) :
    ∀ {p : Prog} {G : Regs → Prop}, p.CallArgs Q G → p.CallArgs P G
  | .done, _, _ => by simp only [Prog.CallArgs]
  | .setRegs _ _ _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact Prog.CallArgs.monoQD h hq
  | .bump _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact Prog.CallArgs.monoQD h hq
  | .skip _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact Prog.CallArgs.monoQD h hq
  | .peek _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact fun v => Prog.CallArgs.monoQD h (hq v)
  | .choose _ _ _, _, hq => by simp only [Prog.CallArgs] at hq ⊢; exact fun v => Prog.CallArgs.monoQD h (hq v)
  | .test _ _ _, _, hq => by
    simp only [Prog.CallArgs] at hq ⊢; exact ⟨Prog.CallArgs.monoQD h hq.1, Prog.CallArgs.monoQD h hq.2⟩
  | .call _ _, _, hq => by
    simp only [Prog.CallArgs] at hq ⊢
    exact ⟨fun s hs => h _ _ (hq.1 s hs), fun v => Prog.CallArgs.monoQD h (hq.2 v)⟩
  | .raise _, _, _ => by simp only [Prog.CallArgs]

/-- A census proof at `PartTakenQ` is one at `CensusQ`. -/
public theorem censusOK2_ofPartTakenQ {f : Form} {w : FormWitness f} (h : PartTakenCensusOK2 PartTakenQ w) :
    PartTakenCensusOK2 CensusQ w :=
  ⟨h.1, h.2.1, h.2.2.1, fun real _ _ cs hc fields =>
    Prog.CallArgs.monoQD (P := @CensusQ) (fun _ _ hq _ => hq) (h.2.2.2.1 real cs hc fields), h.2.2.2.2⟩

end IsaWitness.Std.Cycle.Proof
