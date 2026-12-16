/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.Phases
public import IsaWitness.Cycle.Proof.InstrFrame.Locs
/-!
# The user registers across the end of an `.instr` cycle (M1a P5-1, D1746; sve-byte B1)

`projRegs` reads only locations outside `endFp` (`projLocs_endFp`, by `decide`), so `endAgree`
gives `projRegs t = { projRegs sMid with pc := t.regs._PC }` when the cycle ends at EL0.
-/
@[expose] public section
namespace IsaWitness.Std.Cycle.InstrFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
set_option autoImplicit false

/-- The register locations `projRegs` reads. -/
def projLocs : List Loc :=
  (List.finRange 31).map .gpr ++ (List.finRange 32).map .z ++
  [.nzcv, .pstate .EL, .field .SP_EL0, .field .FPCR, .field .FPSR,
   .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDRRO_EL0]

theorem projLocs_endFp : ∀ l ∈ projLocs, ∀ x ∈ endFp, x.overlaps l = false := by
  decide +kernel

private theorem one {l : Loc} {a b : Regs} (h : Agree [l] a b) : l.copy a b = b :=
  h l (List.mem_singleton_self l)

/-- Agreement on `projLocs` gives the user registers, except the PC. -/
theorem projRegs_of_agree {a b : State} (h : ∀ l ∈ projLocs, Agree [l] a.regs b.regs)
    (hb : b.regs.PSTATE.EL = 0#2) :
    projRegs b = { projRegs a with pc := b.regs._PC } := by
  have mem : ∀ l, l ∈ projLocs → Agree [l] a.regs b.regs := h
  have hEL : a.regs.PSTATE.EL = b.regs.PSTATE.EL := by
    have := congrArg (fun q : Regs => q.PSTATE.EL) (one (mem (.pstate .EL) (by decide)))
    simpa [Loc.copy, PField.set, PField.get] using this
  have hN := congrArg (fun q : Regs => q.PSTATE.N) (one (mem .nzcv (by decide)))
  have hZ := congrArg (fun q : Regs => q.PSTATE.Z) (one (mem .nzcv (by decide)))
  have hC := congrArg (fun q : Regs => q.PSTATE.C) (one (mem .nzcv (by decide)))
  have hV := congrArg (fun q : Regs => q.PSTATE.V) (one (mem .nzcv (by decide)))
  have hSP := congrArg Regs.SP_EL0 (one (mem (.field .SP_EL0) (by decide)))
  have hFC := congrArg Regs.FPCR (one (mem (.field .FPCR) (by decide)))
  have hFS := congrArg Regs.FPSR (one (mem (.field .FPSR) (by decide)))
  have hT0 := agree_b64' (mem (.bBitVec_64 .TPIDR_EL0) (by decide)) .TPIDR_EL0
    (List.mem_singleton_self _)
  have hT1 := agree_b64' (mem (.bBitVec_64 .TPIDRRO_EL0) (by decide)) .TPIDRRO_EL0
    (List.mem_singleton_self _)
  have hG : ∀ i : Fin 31, a.regs.gpr[i] = b.regs.gpr[i] := fun i => by
    have := congrArg (fun q : Regs => q.gpr[i]) (one (mem (.gpr i)
      (by simp [projLocs])))
    simpa [Loc.copy] using this
  have hZr : ∀ i : Fin 32, a.regs._Z[i] = b.regs._Z[i] := fun i => by
    have := congrArg (fun q : Regs => q._Z[i]) (one (mem (.z i) (by simp [projLocs])))
    simpa [Loc.copy] using this
  simp only [Loc.copy] at hN hZ hC hV hSP hFC hFS
  have ha : a.regs.PSTATE.EL = 0#2 := hEL.trans hb
  simp only [projRegs, ha, hb, beq_self_eq_true, ite_true]
  rw [hSP, hFC, hFS, hT0, hT1, hN, hZ, hC, hV]
  congr 1
  · funext i; exact (hG i).symm
  · funext i; rw [hZr i]

section Cycle
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
  {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

/-- **B1 (normal arm).** After an `.instr` cycle ending at EL0, the user registers at `t` are those
after the program (`sMid`), except the PC. -/
theorem endAgree_projRegs (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s)
    (hWR : WitnessedRetry inv s c acc) (hRS : S3RunScope real @LandScopeQ357S inv s)
    {t : State} (hrun : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (hreach : ReachExec s sF sX drawn w) (hform : ExecForm real inv w sX sExec d cs)
    {sMid : State} (hmid : (cs.prog real d.fields).run sExec = .ok () sMid)
    (htEL : t.regs.PSTATE.EL = 0#2) :
    projRegs t = { projRegs sMid with pc := t.regs._PC } :=
  projRegs_of_agree (fun l hl => endAgree H hcs hWR hRS hrun hreach hform hmid l
    (fun x hx => projLocs_endFp l hl x hx)) htEL

omit [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] in
/-- **B1 (exception-taken arm).** -/
theorem endAgree_taken_projRegs (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s)
    (hWR : WitnessedRetry inv s c acc) (hRS : S3RunScope real @LandScopeQ357S inv s)
    {t : State} (hrun : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (hreach : ReachExec s sF sX drawn w) (hform : ExecForm real inv w sX sExec d cs)
    {sMid : State}
    (hmid : (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid)
    (hel : sMid.regs.PSTATE.EL = 0#2) (htEL : t.regs.PSTATE.EL = 0#2) :
    projRegs t = { projRegs sMid with pc := t.regs._PC } :=
  projRegs_of_agree (fun l hl => endAgree_taken H hcs hWR hRS hrun hreach hform hmid hel l
    (fun x hx => projLocs_endFp l hl x (List.mem_append_right _ hx))) htEL

end Cycle

end IsaWitness.Std.Cycle.InstrFrame
