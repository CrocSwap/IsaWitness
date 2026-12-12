/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteErrorTrace
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
public import IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Std.Leak.Sve
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {W : Footprint} {sX s t : State} {acc : AccessDescriptor}
  {p vl : Nat} {e : Sail.Error exception}

private theorem read_fixed (inv : ExecInvW W sX s) (hq : SveByteReadQ s 1 acc)
    (u : State) : SveByteReadQ u 1 acc := by
  obtain ⟨n, k, hw, hr, at0, rc, ex, ord, el, ss, tx, rest⟩ := hq
  obtain ⟨he, hs, ht⟩ := accFixed_of_execInvW inv el ss tx
  exact ⟨n, k, hw, hr, at0, rc, ex, ord, .inr he, .inr hs, .inr ht, rest⟩

private theorem read_step {va : BitVec 64} {v : BitVec (1 * 8)}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (hq : SveByteReadQ s 1 acc) (inv : ExecInvW W sX s)
    (ok : Mem_read va 1 acc s = .ok v t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, false)] := by
  have pre := memReadPremiseV2_of_sveByteReadQ (va := va) ram mem inv hq
  have good := memRead_runOK2_of_premiseV2 hw ha inv pre
  rw [ok] at good
  exact ⟨(runOK2_ok _ _).mp good, read_trace hq ram mem host wb inv ok⟩

public theorem load_success_trace (mask : BitVec p) (zt : Fin 32) (data : BitVec 8) (result : BitVec vl)
    (lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s) (hq : SveByteReadQ s 1 acc)
    (ran : (load mask zt lanes addr acc data result).run s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) =
      ((List.range' 0 lanes).filter fun (i : Nat) => Mask.active mask 8 i).map (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, false)) := by
  obtain ⟨u, completed, ev⟩ := load_completed mask zt lanes addr acc data result s t ran
  obtain ⟨afterInv, pre, tr⟩ := sve_completed_trace (row := (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, false))) completed inv
    (by
      intro j _ x v y hx ok
      exact read_step hw ha ram mem host wb (read_fixed inv hq x) hx ok)
  refine ⟨pre.trans (EventsPrefix.of_eq ev), ?_⟩
  have same : eventDelta s t = eventDelta s u := by unfold eventDelta; rw [ev]
  rw [same, tr]

public theorem load_fault_trace (mask : BitVec p) (zt : Fin 32) (data : BitVec 8) (result : BitVec vl)
    (lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s) (hq : SveByteReadQ s 1 acc)
    (ran : (load mask zt lanes addr acc data result).run s = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧ EventsPrefix s t ∧
    ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State), ((List.range' 0 lanes).filter fun (i : Nat) => Mask.active mask 8 i) = done ++ i :: rest ∧
      Completed (fun (i : Nat) => Mem_read (addr (Int.ofNat i)) 1 acc) done s u ∧ ExecInvW W sX u ∧
      Mem_read (addr (Int.ofNat i)) 1 acc u = .error e t ∧
      dataVATraceV3 (eventDelta s t) = done.map (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, false)) := by
  obtain ⟨done, i, rest, u, cut, completed, bad⟩ := (load_fault mask zt lanes addr acc data result s e t).mp ran
  obtain ⟨afterInv, pre, tr⟩ := sve_completed_trace (row := (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, false))) completed inv
    (by
      intro j _ x v y hx ok
      exact read_step hw ha ram mem host wb (read_fixed inv hq x) hx ok)
  obtain ⟨kind, post, silent, _⟩ := read_error_trace hw ha ram mem host afterInv (read_fixed inv hq u) bad
  refine ⟨kind, pre.trans post, done, i, rest, u, cut, completed, afterInv, bad, ?_⟩
  rw [pre.eventDelta_append post, dataVATraceV3_append, tr, silent, List.append_nil]

private theorem write_fixed (inv : ExecInvW W sX s) (hq : SveByteWriteQ s 1 acc)
    (u : State) : SveByteWriteQ u 1 acc := by
  obtain ⟨n, k, hw, hr, at0, rc, ex, aq, ap, rl, el, ss, tx, rest⟩ := hq
  obtain ⟨he, hs, ht⟩ := accFixed_of_execInvW inv el ss tx
  exact ⟨n, k, hw, hr, at0, rc, ex, aq, ap, rl, .inr he, .inr hs, .inr ht, rest⟩

private theorem write_step {va : BitVec 64} {v : BitVec (1 * 8)}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (hq : SveByteWriteQ s 1 acc) (inv : ExecInvW W sX s)
    (ok : Mem_set va 1 acc v s = .ok () t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, true)] := by
  have pre := memWritePremiseV2_of_sveByteWriteQ (va := va) hw ha ram mem inv v hq
  have good := memWrite_runOK2_of_premiseV2 hw ha ram inv pre
  rw [ok] at good
  exact ⟨(runOK2_ok _ _).mp good, write_trace hq ram mem host wb inv ok⟩

public theorem store_success_trace (mask : BitVec p) (src : BitVec vl) (w : Nat)
    (lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s) (hq : SveByteWriteQ s 1 acc)
    (ran : (store mask src w lanes addr acc).run s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) =
      ((List.range' 0 lanes).filter fun (i : Nat) => Mask.active mask w i).map (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, true)) := by
  have completed := (store_completed mask src w lanes addr acc s t).mp ran
  obtain ⟨afterInv, pre, tr⟩ := sve_completed_trace (row := (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, true))) completed inv
    (by
      intro j _ x v y hx ok
      cases v
      exact write_step hw ha ram mem host wb (write_fixed inv hq x) hx ok)
  exact ⟨pre, tr⟩

public theorem store_fault_trace (mask : BitVec p) (src : BitVec vl) (w : Nat)
    (lanes : Nat) (addr : Int → BitVec 64)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s) (hq : SveByteWriteQ s 1 acc)
    (ran : (store mask src w lanes addr acc).run s = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧ EventsPrefix s t ∧
    ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State), ((List.range' 0 lanes).filter fun (i : Nat) => Mask.active mask w i) = done ++ i :: rest ∧
      Completed (fun (i : Nat) => Mem_set (addr (Int.ofNat i)) 1 acc (lowByte src w i)) done s u ∧ ExecInvW W sX u ∧
      Mem_set (addr (Int.ofNat i)) 1 acc (lowByte src w i) u = .error e t ∧
      dataVATraceV3 (eventDelta s t) = done.map (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, true)) := by
  obtain ⟨done, i, rest, u, cut, completed, bad⟩ := (store_fault mask src w lanes addr acc s e t).mp ran
  obtain ⟨afterInv, pre, tr⟩ := sve_completed_trace (row := (fun i : Nat => (some (addr (Int.ofNat i)).toNat, 1, true))) completed inv
    (by
      intro j _ x v y hx ok
      cases v
      exact write_step hw ha ram mem host wb (write_fixed inv hq x) hx ok)
  obtain ⟨kind, post, silent, _⟩ := write_error_trace hw ha ram mem host afterInv (write_fixed inv hq u) bad
  refine ⟨kind, pre.trans post, done, i, rest, u, cut, completed, afterInv, bad, ?_⟩
  rw [pre.eventDelta_append post, dataVATraceV3_append, tr, silent, List.append_nil]

end IsaWitness.Std.Leak.Sve
