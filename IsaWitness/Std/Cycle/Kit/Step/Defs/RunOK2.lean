/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
public import IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Model.Agree
public import IsaWitness.Std.Arch.Exception.Internal.RestoreCompose
public import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-! Definitions of `IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2` (H6 split). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std
public section
/-- A program suffix with no call and no raise other than SEE, UNDEFINED, UNPREDICTABLE: it cannot take an
exception. -/
def Prog.Late (p : Prog) : Prop := p.Calls [] ∧ p.Raises [.undefined, .see, .unpredictable]

/-- Every value draw (`choose`) the program makes is safe (`Undef.Safe`). Only the program's own draws are
constrained; this replaces the earlier per-site premise `∀ u, site ∈ ks → u.Safe`, which quantified over all
draws and so failed whenever a choice site existed (ct-1, 2026-12-10). -/
@[expose] def Prog.DrawsSafe : Prog → Prop
  | .done => True
  | .setRegs _ _ _ k => Prog.DrawsSafe k
  | .bump _ k => Prog.DrawsSafe k
  | .skip _ k => Prog.DrawsSafe k
  | .peek _ k => ∀ v, Prog.DrawsSafe (k v)
  | .choose _ u k => u.Safe ∧ ∀ v, Prog.DrawsSafe (k v)
  | .test _ t e => Prog.DrawsSafe t ∧ Prog.DrawsSafe e
  | .call _ k => ∀ v, Prog.DrawsSafe (k v)
  | .raise _ => True

namespace Prog.DrawsSafe
end Prog.DrawsSafe
/-- Every register update of the program avoids `R`, unless only a `Prog.Late` suffix follows it. -/
@[expose] def Prog.ViewQuiet (R : List Loc) : Prog → Prop
  | .done => True
  | .setRegs _ fp _ k => ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧ Prog.ViewQuiet R k) ∨ k.Late
  | .bump _ k => Prog.ViewQuiet R k
  | .skip _ k => Prog.ViewQuiet R k
  | .peek _ k => ∀ v, Prog.ViewQuiet R (k v)
  | .choose _ _ k => ∀ v, Prog.ViewQuiet R (k v)
  | .test _ t e => Prog.ViewQuiet R t ∧ Prog.ViewQuiet R e
  | .call _ k => ∀ v, Prog.ViewQuiet R (k v)
  | .raise _ => True

namespace Prog.ViewQuiet
variable {R : List Loc}
end Prog.ViewQuiet
/-- The call-argument condition `Q` holds at every call, under the guard the path to it establishes: a `peek`
fixes the value read, a `test` records which branch was taken (as: some state with these registers takes it), and a
register update forgets the guard; after a call the guard is the exact post-state of a run of the call returning
`v` from a guarded state (so after an always-erroring call it is `False`). Draw steps keep it (they keep the
registers). -/
@[expose] def Prog.CallArgs (Q : ∀ {α : Type}, State → Call α → Prop) : (Regs → Prop) → Prog → Prop
  | _, .done => True
  | G, .setRegs g _ _ k => Prog.CallArgs Q (fun r => ∃ s : State, G s.regs ∧ r = g s s.regs) k
  | G, .bump _ k => Prog.CallArgs Q G k
  | G, .skip _ k => Prog.CallArgs Q G k
  | G, .peek f k => ∀ v, Prog.CallArgs Q (fun r => G r ∧ f r = v) (k v)
  | G, .choose _ _ k => ∀ v, Prog.CallArgs Q G (k v)
  | G, .test c t e =>
      Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = true) t ∧
        Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = false) e
  | G, .call c k => (∀ s, G s.regs → Q s (c s)) ∧
      ∀ v, Prog.CallArgs Q (fun r => ∃ s t, G s.regs ∧ (c s).run s = .ok v t ∧ t.regs = r) (k v)
  | _, .raise _ => True

namespace Prog.CallArgs
variable {Q : ∀ {α : Type}, State → Call α → Prop} {G : Regs → Prop}
end Prog.CallArgs
end
end IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
/-- `RunOK` with the strong invariant `Is` on normal results and the weak `Iw` on untaken error results. -/
@[expose] def RunOK2 {α : Type} (Is Iw E : State → Prop) : EStateM.Result (Sail.Error exception) State α → Prop
  | .ok _ t => Is t
  | .error (.User e) t => AllowedExc e ∧ (if IsExceptionTaken e then E t else Iw t)
  | .error _ _ => False

/-- The weak execution invariant (after a late write): every conjunct of `ExecInv` but entry-read agreement. -/
def ExecW (sX u : State) : Prop :=
  CycleExecReady u ∧ ExecFrame u.regs ∧ KernelMaintainedCfg u.regs ∧ Register.ShouldAdvanceIT.get u.regs = false ∧
    (∀ va, Translate.cfgAt u va = Translate.cfgAt sX va) ∧ Cycle.TakenInv sX u

/-- **The execution invariant** of a form program run from `sX`, up to a raising call. -/
def ExecInv (sX u : State) : Prop :=
  ExecW sX u ∧ Agree Exception.Iesb.entryReadLocs sX.regs u.regs

/-- What `KernelMaintainedCfg` reads. -/
def kmcLocs : List Loc :=
  [.bBitVec_32 ._EDSCR, .bBitVec_32 .EDESR, .bBitVec_32 ._EDECCR, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
   .bBitVec_64 .MDSCR_EL1, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMSCR_EL1, .bBitVec_64 .PMSCR_EL2,
   .bBool .SPESampleInFlight, .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2,
   .bBitVec_64 .MAIR_EL1, .bBitVec_64 .MAIR_EL2, .bBitVec_64 .MAIR_EL3, .field .FeatureImpl,
   -- `EL0E0pd1` (decision 178a): ELIsInHost(EL0)'s registers and the two TCRs
   .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_32 .SCR]

/-- The invariant with the write footprint: `ExecInv`, and the registers differ from `sX` only on `W`. -/
def ExecInvW (W : Footprint) (sX u : State) : Prop :=
  ExecInv sX u ∧ W.restore sX.regs u.regs = sX.regs

end
end IsaWitness.Std.Cycle.Proof
