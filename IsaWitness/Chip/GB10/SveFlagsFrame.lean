/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveFetchExec
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Proof.S3PartsSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.SveFetchFrame
public import IsaWitness.Chip.GB10.SveRetiredFlags
public import IsaWitness.Chip.GB10.SveStageOneFrame
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

theorem sve_fetch_flags {s sF sX : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (hReach : ReachExec s sF sX drawn w) :
    sX.regs.PSTATE.N = s.regs.PSTATE.N ∧ sX.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    sX.regs.PSTATE.C = s.regs.PSTATE.C ∧ sX.regs.PSTATE.V = s.regs.PSTATE.V := by
  have flags := SveFetchExample.setup_field (fun r => (r.PSTATE.N,r.PSTATE.Z,r.PSTATE.C,r.PSTATE.V))
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H hReach
  simpa only [Prod.mk.injEq] using flags

/-- Only the decoder can affect NZCV during these user returns. -/
theorem gb10_sve_stage_one_flags {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
      (∃ e, lookup inventory k = some e ∧ WordResult e w sX) ∧
      ∃ t u, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
        CycleExecReady t ∧
        (sX.regs.PSTATE.N = s.regs.PSTATE.N ∧ sX.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
         sX.regs.PSTATE.C = s.regs.PSTATE.C ∧ sX.regs.PSTATE.V = s.regs.PSTATE.V) ∧
        (final.regs.PSTATE.N = t.regs.PSTATE.N ∧ final.regs.PSTATE.Z = t.regs.PSTATE.Z ∧
         final.regs.PSTATE.C = t.regs.PSTATE.C ∧ final.regs.PSTATE.V = t.regs.PSTATE.V) := by
  obtain ⟨obs,drawn,sF,sX,reach,result,t,u,dec,pmu,done,phase,_⟩ :=
    gb10_sve_stage_one_frame H matched aligned view h ok user
  exact ⟨obs,drawn,sF,sX,reach,result,t,u,dec,pmu,done,phase,
    sve_fetch_flags H reach,sve_retired_flags phase pmu done⟩

end IsaWitness.Chip.GB10
end
