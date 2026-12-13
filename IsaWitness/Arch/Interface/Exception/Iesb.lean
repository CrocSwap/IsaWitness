/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.EntryFps
public import IsaWitness.Arch.Interface.Exception.SveRestore
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Exception.Internal.EntryIesb);
  body verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Model

/-- The SVE, branch-record and SPE footprint components used by the E1 receipt. -/
@[expose] def entrySub : SubFootprints where
  sve := sveFp
  brbe := brbeFp
  spe := speSub

/-- The register and memory receipt for an observed entry. -/
@[expose] def Receipt (sub : SubFootprints) (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) (s t : State) : Prop :=
  ∃ (q : EntryQ) (d : EntryDraws),
    q.Reads el rec off s ∧
    t.regs.bank_BitVec_64 (elrOf el) = ret ∧
    t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d ∧
    t.regs.PSTATE = { entryPState q el s.regs.PSTATE with
      N := s.regs.PSTATE.N, Z := s.regs.PSTATE.Z, C := s.regs.PSTATE.C, V := s.regs.PSTATE.V } ∧
    t.regs._PC = q.pc ∧
    (reports rec = true → t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec) ∧
    (entryFootprint el (sub.sve ++ sub.brbe ++ sub.spe)).restore s.regs t.regs = s.regs ∧
    t.mem = s.mem ∧ t.tags = s.tags


end IsaWitness.Std.Exception.Iesb
