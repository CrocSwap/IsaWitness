/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Read
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Cycle.Export.S3CallSub
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Release.Export.ErrorCallScope
public import IsaWitness.ModelIface.Step.Interface.S3MemSet

@[expose] public section
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Release.Export.Faults IsaWitness.Release.Instruction.Syndrome
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Release.Instruction.Lanes
namespace IsaWitness.Release.Export.SvcOnly
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
set_option autoImplicit false

theorem writeP_nonSvc {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} {v : BitVec (n * 8)}
    (hq : WritePQ n acc pair) :
    RunOK2 (ExecInvW W sX) (ExecW sX) NonSvcExit
      (Mem_set__1 va n acc pair v u) := by
  have hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts := inferInstance
  have hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts := inferInstance
  obtain ⟨hWd, hEl0, hNs, hTy, hTx0, hNf, hFf, hLs, hTa, hA32, hWr, _, _, hRcw,
    _, hPair, _⟩ := hq
  have hPlain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩
  obtain ⟨c, hSc⟩ := inScope_of_execInvW' hB hI va acc hEl0 hNs hTy hPlain
  have hNotFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hFetchFalse : ∀ al, (Translate.accessOf acc al).fetch = false := fun al => by
    unfold Translate.accessOf; rcases hTy with h | h <;> rw [h] <;> rfl
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  have hRes := hCS.memSet1_normal_or_taken (Inv := Inv) (Done := ReadTerminal u) pair v
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht.1)
    hSc hTy hWr hRcw hLs hTx0 (memPremises_of_execInvW' hB hI hM) hI.1.1.2.1.1.2.1 hWd
    (fun hp _ _ => hPair hp)
    (fun t addr k al ⟨hrt, hTIt⟩ hk hqk => by
      obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hrt hTIt addr acc
        hEl0 hNs hTy hPlain
      have hcfgU : Translate.cfgAt u addr = some c' := hFT.cfgAt_some_of_regs hSc'.cfg hrt.symm
      have hcfgX : Translate.cfgAt sX addr = some c' := (hI.1.1.2.2.2.2.1 addr).symm.trans hcfgU
      refine ⟨c', hSc', fun alt halt => ⟨?_, fun pa attrs ng gp hok => ?_⟩⟩
      · refine ⟨hrt, ?_⟩
        cases hu : alt.update with
        | none =>
          exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate]) rfl hTIt
        | some upd =>
          exact takenInv_update_at' hTIt hcfgX halt hu rfl (by simp)
      · obtain ⟨hmm, hlt, _⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hrt hTIt hSc'.cfg
          (hFetchFalse al) hk hqk alt halt pa attrs ng gp hok
        refine ⟨hmm, hlt, page_of_quantity' hk hqk halt hok, fun m' hdiff hdom => ⟨hrt, ?_⟩⟩
        have hMid : TakenInv sX { t with mem := Translate.applyUpdate c'.ee t.mem alt.update } := by
          cases hu : alt.update with
          | none =>
            exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate]) rfl hTIt
          | some upd =>
            exact takenInv_update_at' hTIt hcfgX halt hu rfl (by simp)
        obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate' hTIt hcfgX _).2 alt halt pa attrs ng gp hok
        exact takenInv_page' hB hMid hcfgX (hFetchFalse al) hWr h0 ho0 rfl hdiff hdom)
    (fun addr fault before ⟨hrb, _⟩ hsh hdata =>
      read_terminal hI.1.1 hdata before hrb addr fault before hsh rfl rfl)
    (fun addr before ⟨hrb, _⟩ =>
      alignmentAbort_taken_with_terminal acc addr hLs
        (read_terminal hI.1.1 hNotFetch before hrb))
  rcases hRes with ⟨t, hok, hrt, hTIt⟩ | ⟨tE, herr, term⟩
  · rw [hok]
    exact execInvW_of_sameRegs_takenInv' hI hrt hTIt
  · exact runOK2_of_taken_nonSvc herr (readTerminal_nonSvc term)

theorem writeP_nonSvcCalls {W : Footprint} {r : State}
    (back : DataMemoryBacked r) (mem : MemPremises r) :
    NonSvcCalls W [.writeP] r := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | writeP va n acc pair v =>
      have arg : PartTakenQ u (.mem (.writeP va n acc pair v)) := hq.scope
      have res := writeP_nonSvc (va := va) (v := v) (acc := acc) back mem hi (writePQ_of hi arg)
      exact ⟨fun _ => res, fun _ => runOK2_execInvW_to_execW res⟩
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end IsaWitness.Release.Export.SvcOnly
