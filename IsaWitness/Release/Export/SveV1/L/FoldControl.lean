/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Control
public import IsaWitness.ModelIface.Step.Export.SveV1.B
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Values
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false
open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local instance] stepSupplier

open SimdAccess SimdLength

private theorem writeControl {vl : Nat} (zt : Fin 32) (v : BitVec vl) (m : State)
    [draw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [pr : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
    [len : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts] :
    ∃ t val, (writeZ zt v).run m = .ok () t ∧ t.regs = SimdReg.updateZ zt val m.regs ∧
      t.mem = m.mem ∧ t.tags = m.tags := by
  let u := BtiStep.bumpsState (lengthSites (streaming m.regs) m.regs) m
  have fr : GateFrame m u := GateFrame.bumps _ _
  have eq : (writeZ zt v).run m = (SimdReg.store zt (fun _ => v) vl).run u := by
    cases hs : streaming m.regs <;>
      simp only [writeZ, testRegs, pr.run_test, hs, ite_true, Bool.false_eq_true,
        ite_false, len.lengthSetup_run, u]
  obtain ⟨zero, choose⟩ := draw.undef_pure .bool trivial (nextLabel 514 u) (bumpState 514 u)
  rw [eq]
  simp only [SimdReg.store, SimdReg.storeWith, pr.run_choose, choose]
  refine ⟨_, SimdReg.updatedZValue u.regs._Z[zt] v vl zero, rfl, ?_, fr.2.1, trivial⟩
  rw [← fr.1]
  rfl

private theorem loadPass {W : Footprint} {sX s t : State} {ids : List Nat}
    {addr : Int → BitVec 64} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (fold : ByteFold (fun i u v => ∃ b, Mem_read (addr i) 1 acc u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ExecInvW W sX t ∧ t.regs = s.regs := by
  induction ids generalizing s with
  | nil => cases fold; exact ⟨inv, rfl⟩
  | cons i ids ih =>
    cases fold with
    | next run rest =>
      obtain ⟨_, run⟩ := run
      rcases loadByteControl (va := addr i) kind el ns plain ram inv memory with
        ⟨_, u, ok, iu, regs⟩ | ⟨u, bad, _⟩
      · rw [ok] at run
        cases run
        obtain ⟨it, hr⟩ := ih iu rest
        exact ⟨it, hr.trans regs⟩
      · rw [bad] at run
        cases run

private theorem loadFail {W : Footprint} {sX s t : State} {ids done : List Nat}
    {addr : Int → BitVec 64} {acc : AccessDescriptor} {i : Nat} {e : Sail.Error exception}
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX)
    (fold : ByteFold (fun j u v => ∃ b, Mem_read (addr j) 1 acc u = .ok b v)
      (fun j u v => Mem_read (addr j) 1 acc u = .error e v) ids s t done (some i)) :
    e = .User (.Error_ExceptionTaken ()) ∧ SveAbortTrace (addr i) acc s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false := by
  induction ids generalizing s done with
  | nil => cases fold
  | cons j ids ih =>
    cases fold with
    | stop run =>
      rcases loadByteControl (va := addr i) kind el ns plain ram inv memory with
        ⟨_, u, ok, _⟩ | ⟨u, bad, trace, idle⟩
      · rw [ok] at run
        cases run
      rw [bad] at run
      cases run
      exact ⟨rfl, trace, idle⟩
    | next run rest =>
      obtain ⟨_, run⟩ := run
      rcases loadByteControl (va := addr j) kind el ns plain ram inv memory with
        ⟨_, u, ok, iu, regs⟩ | ⟨u, bad, _⟩
      · rw [ok] at run
        cases run
        obtain ⟨eq, trace, idle⟩ := ih iu rest
        rw [regs] at trace
        exact ⟨eq, trace, idle⟩
      · rw [bad] at run
        cases run

theorem loadFoldControl {W : Footprint} {sX s u : State}
    {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (data : BitVec 8) (init : BitVec vl)
    (tag : Bool) (seed : AccessDescriptor) (same : u = {s with choiceOcc := u.choiceOcc})
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let acc := accSVEV2 .MemOp_LOAD false true tag seed s.regs
    let res := (load mask zt lanes addr acc data init).run u
    (∃ t m v, res = .ok () t ∧ ExecInvW W sX m ∧ m.regs = s.regs ∧
      t.regs = SimdReg.updateZ zt v s.regs ∧ t.mem = m.mem ∧ t.tags = m.tags) ∨
    (∃ t va, ∃ a : AccessDescriptor, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      a.acctype = AccessType.AccessType_SVE ∧ SveAbortTrace va a s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) := by
  intro acc res
  have regs : u.regs = s.regs := congrArg (·.regs) same
  have iu : ExecInvW W sX u :=
    readSame regs (congrArg (·.mem) same) (congrArg (·.tags) same) inv
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  rcases loadFold mask zt lanes addr acc data init u with
    ⟨m, v, fold, ok⟩ | ⟨done, i, e, t, fold, bad⟩
  · obtain ⟨im, hr⟩ := loadPass (addr := addr) rfl el ns plain ram iu memory fold
    obtain ⟨t, val, wr, effect, mem, tags⟩ := writeControl zt v m
    rw [hr, regs] at effect
    exact .inl ⟨t, m, val, ok.trans wr, im, hr.trans regs, effect, mem, tags⟩
  · obtain ⟨eq, trace, idle⟩ := loadFail (addr := addr) rfl el ns plain ram iu memory fold
    rw [regs] at trace
    rw [eq] at bad
    exact .inr ⟨t, addr i, acc, bad, rfl, trace, idle⟩

end IsaWitness.Std.SveV1
