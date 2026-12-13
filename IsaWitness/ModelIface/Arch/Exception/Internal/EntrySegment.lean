/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.EntrySegment
import IsaWitness.ModelIface.Arch.Exception.Defs.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Shared normalized segment for the exception-entry receipt proofs. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem EntryCtx.iesb {el : BitVec 2} {s : State} (ctx : EntryCtx el s) : Iesb.EntryCtx el s :=
  ⟨ctx.haveEL, ctx.targetA64, ctx.notBelow, ctx.el_ne0, ctx.fromA64, ctx.notHalted, ctx.noTx,
      ctx.secState⟩

theorem takeException_onlyTaken_of_segment {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64}
    {off : Int} {s t : State} {e : exception} (hq : CatchQuiet s)
    (h : EntrySeg2 el rec ret off s e t) : e = .Error_ExceptionTaken () := by
  obtain ⟨s2, u, hr, hm, h⟩ := h
  have hu := mz_osec el s2
  rw [hm] at hu
  rw [seg2_pre] at h
  obtain ⟨_, v, hv, h⟩ := bind_user h (pre2_noUser el rec ret off u)
  have hv' := pre2_osec el rec ret off u
  rw [hv] at hv'
  have quiet : (osec v).extractLsb' 0 32 = 0#32 := by
    change osec u = osec s2 at hu
    change osec v = osec u at hv'
    rw [hv', hu]
    simpa only [CatchQuiet, osec, hr] using hq
  obtain ⟨hcn, _⟩ := catch_quiet v quiet
  change ((CheckExceptionCatch true >>= fun _ => EndOfInstruction ()) v) = _ at h
  obtain ⟨_, _, _, hend⟩ := bind_user h hcn
  simp only [EndOfInstruction, PreSail.sailThrow, sailThrow, EStateM.throw,
      EStateM.Result.error.injEq,
    Sail.Error.User.injEq] at hend
  exact hend.1.symm

theorem takeException_trace_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) :
    ∃ (vo : Int) (spsr : BitVec 64) (u u3 u3' : State), u.regs.PSTATE = s.regs.PSTATE ∧
      voBlock el off u = .ok vo u3 ∧ spsrBlock el rec u3 = .ok spsr u3' ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧ t.regs.bank_BitVec_64 (spsrOf el) = spsr ∧
      t.regs.PSTATE.EL = el ∧ t.regs.PSTATE.nRW = 0#1 ∧ t.regs.PSTATE.SP = 1#1 := by
  obtain ⟨s2, u, h2r, hm, hs2⟩ := h
  have hou : osec u = osec s := by
    have h := mz_osec el s2
    rw [hm] at h
    exact h.trans (by simp [osec, h2r])
  have hpu : u.regs.PSTATE = s.regs.PSTATE := by
    have h := mz_pstate el s2
    rw [hm] at h
    exact h.trans (by simp [pst, h2r])
  obtain ⟨vo, spsr, u3, u3', hvo, hsp, rest⟩ := seg2_trace el rec ret off u t e (by
      rw [hou]; exact hq) hs2
  exact ⟨vo, spsr, u, u3, u3', hpu, hvo, hsp, rest⟩

end IsaWitness.Std.Exception
