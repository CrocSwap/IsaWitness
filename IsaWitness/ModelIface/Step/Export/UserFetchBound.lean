/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Fetch.UserFetchWalkDefs
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Step.Fetch.Internal.UserFetchLog
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Mem IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hStore : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]

variable [align : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
include align hStore in
theorem fetchReadLog {s t : State} {c : Cfg} {w : BitVec 32} {draw : __InstrEnc × BitVec 32}
    (sc : FetchScope s) (cfg : cfgAt s s.regs._PC = some c)
    (view : fetchWord? s s.regs._PC = some w)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (bound : ∀ a ∈ (translate c (memOf s) fetchAccess s.regs._PC).reads, a + 8 ≤ 2^64)
    (nu : ∀ a ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts, a.update = none)
    (run : __FetchInstr s.regs._PC s = .ok draw t) : WordLog s t := by
  obtain ⟨acc,c',desc,scope⟩ := sc.scope
  obtain rfl := Option.some.inj (cfg.symm.trans scope.cfg)
  obtain ⟨_,created,create,rfl,frame,access,tag,tx⟩ := ifetchAcc_run desc
  obtain ⟨valid,ns⟩ := scope_security scope
  let m := { created with regs := Register.BTypeCompatible.set false created.regs }
  have mr : m.regs = Register.BTypeCompatible.set false s.regs :=
    congrArg (Register.BTypeCompatible.set false) frame.1
  obtain ⟨_,u,step,fr⟩ := checkSoftwareStep_off m
    (by rw [mr]; exact sc.ready.el0) (by rw [mr]; exact scope.noA32)
    (by rw [mr]; exact valid) (by rw [mr]; exact ns) (by rw [mr]; exact sc.softwareStepOff)
  have ur := fr.1.trans (congrArg (Register.__InstructionStep.set false) mr)
  have upc : u.regs._PC = s.regs._PC := by rw [ur]; rfl
  have ua : u.regs.PSTATE.nRW = 0#1 := by rw [ur]; exact sc.ready.aarch64
  have al := sc.ready.aligned
  have pcOk : AArch64_CheckPCAlignment () u = .ok () u := by
    have low : (Sail.BitVec.castWidth (Sail.BitVec.extractLsb u.regs._PC 1 0) :
        BitVec 2) = 0#2 := by
      apply BitVec.eq_of_toNat_eq
      rw [upc,castWidth_toNat _ rfl,sextract_toNat]
      simpa using al
    unfold AArch64_CheckPCAlignment
    simp only [Bind.bind,EStateM.bind,IsaWitness.Std.thisInstrAddr_run,low,bne_self_eq_false,
      Bool.false_eq_true,ite_false,Pure.pure,EStateM.pure]
  obtain ⟨word,z,read,il,log⟩ := singleReadLog (s := u) al tag tx (fun v f =>
    fetchAtCut scope access hreg hmde hhde bound nu al sc.ready.legal view (f.1.trans ur)
      (f.2.1.trans (fr.2.1.trans frame.2.1)))
  have result : Runs (__FetchInstr s.regs._PC) s (fun _ v => WordLog s v) := by
    unfold __FetchInstr
    refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.boolAt _) fun _ => ?_)
    refine Runs.bind (Runs.quiet (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
    refine Runs.bind ⟨_,_,create,Runs.bind ⟨(),_,rfl,Runs.bind ⟨_,_,step,?_⟩⟩⟩
    refine Runs.bind ⟨u.regs.PSTATE,u,rfl,?_⟩
    simp only [ua,beq_self_eq_true,ite_true]
    refine Runs.bind ⟨_,_,pcOk,Runs.bind ⟨u.regs._PC,u,rfl,?_⟩⟩
    rw [upc]
    refine Runs.bind ⟨_,_,read,Runs.bind ?_⟩
    unfold AArch64_CheckIllegalState
    refine Runs.bind (Runs.quiet (by unfold undefined_ExceptionRecord; quiet_tac) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.boolAt _) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.intAt _) fun _ => ?_)
    refine Runs.bind ⟨z.regs.PSTATE,z,rfl,?_⟩
    simp only [il,BitVec.reduceBEq,Bool.false_eq_true,ite_false]
    exact Runs.pure (Runs.pure ((ReadLog.eq (fr.2.2.1.trans frame.2.2.1)).beforeWord log))
  obtain ⟨_,_,eq,h⟩ := result
  rw [run] at eq
  cases eq
  exact h
end IsaWitness.Std.Leak.FetchND.V3
