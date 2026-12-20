/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C015b
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.EdscrRMW
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.RegsSameGen
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.PCPrefix
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.FetchHook
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Spine

@[expose] public noncomputable section
/-!
# D2758: the top of the cycle, `__TopLevel`, from `OEL0Fetch`

`OEL0Fetch s m u` is `OEL0S s m u` plus `NoGICFetch s (_PC u)` (`FetchHook.lean`, D2771/D2782):
the current `_PC` fetches off the GIC. Every step of `__TopLevel` before the fetch has a keep
lemma (`Gen`) and keeps `_PC` (`PCKeep`, `PCPrefix.lean`), so `OEL0Fetch` holds at
`PC_read ()`, which reads `_PC`; the fetch (`origS_memSingle_read_ifetch`) then needs nothing
more. After the fetch the cycle continues from `OEL0S`.

* The generator lemmas this needs: the `EDSCR` read-modify-write steps (`Halt__1`, the
  `CheckPending*Catch` steps, `CheckResetCatch`, `UpdateEDSCRFields`) in keep mode, now that
  `EdscrRMW.lean` gives `Gen` its `EDSCR` rule; `PCKeep` of the steps of `__FetchInstr`; and the
  steps after the instruction (from `OTT`) and the exception handlers in their modes.
* `origS_fetchInstrF`, `origS_instrExecF`, `origS_topLevelF`: the spine, by hand, one step at a
  time (`fstep`: a keep lemma and `PCKeep`; `sstep`: a keep lemma from `OEL0S`).
* `orig_topLevel_fetch`: `Orig OEL0Fetch OTT (__TopLevel ())`, given the `ExecuteA64` lemma.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

#rs_direct_range ArmFull.Functions.ExternalSecureInvasiveDebugEnabled 0 300
#rs_direct_fn ArmFull.Functions.ExternalSecureInvasiveDebugEnabled
#rs_direct_range ArmFull.Functions.ExternalRootInvasiveDebugEnabled 0 300
#rs_direct_fn ArmFull.Functions.ExternalRootInvasiveDebugEnabled
#rs_direct_fn ArmFull.Functions.__UNKNOWN_bit
#rs_direct_fn ArmFull.Functions.__UNKNOWN_bits
#o_keep_fn ArmFull.Functions.ExternalSecureInvasiveDebugEnabled
#o_keep_fn ArmFull.Functions.ExternalRootInvasiveDebugEnabled
#o_keep_fn ArmFull.Functions.UpdateEDSCRFields
#o_keep_fn ArmFull.Functions.Halt__1
#o_keep_fn ArmFull.Functions.Halt
#o_keep_fn ArmFull.Functions.CheckPendingOSUnlockCatch
#o_keep_fn ArmFull.Functions.CheckPendingResetCatch
#o_keep_fn ArmFull.Functions.CheckPendingExceptionCatch
#o_keep_fn ArmFull.Functions.CheckResetCatch

#pk_direct_fn ArmFull.Functions.undefined___InstrEnc
#pk_direct_range ArmFull.Functions.undefined_InterruptReq 0 3000
#pk_direct_fn ArmFull.Functions.undefined_InterruptReq
#o_keep_fn ArmFull.Functions.undefined_InterruptReq
#o_keep_fn ArmFull.Functions.undefined___InstrEnc
#pk_direct_range ArmFull.Functions.CreateAccDescIFetch 0 3000
#pk_direct_fn ArmFull.Functions.CreateAccDescIFetch
#pk_direct_range ArmFull.Functions.SetBTypeCompatible 0 3000
#pk_direct_fn ArmFull.Functions.SetBTypeCompatible
#pk_direct_range ArmFull.Functions.CheckSoftwareStep 0 3000
#pk_direct_fn ArmFull.Functions.CheckSoftwareStep
#pk_direct_range ArmFull.Functions.AArch64_CheckPCAlignment 0 3000
#pk_direct_fn ArmFull.Functions.AArch64_CheckPCAlignment


#o_mode_fn ArmFull.Functions.SPEPostExecution U
#o_mode_fn ArmFull.Functions.AArch64_ExecutingERETInstr U
#o_mode_fn ArmFull.Functions.AArch64_UndefinedFault N
#o_mode_fn ArmFull.Functions.AArch32_TakeUndefInstrException N deep
#o_mode_fn ArmFull.Functions.AArch32_UndefinedFault N deep
#o_mode_fn ArmFull.Functions.UnallocatedA32_Instruction U
#o_mode_fn ArmFull.Functions.UnallocatedT32_16_Instruction U
#o_mode_fn ArmFull.Functions.UnallocatedT32_32_Instruction U
#o_mode_fn ArmFull.Functions.AArch32_ITAdvance U
#o_mode_fn ArmFull.Functions.SSAdvance U
#o_mode_fn ArmFull.Functions.AArch64_TakePhysicalSErrorException N
#o_mode_fn ArmFull.Functions.AArch32_TakePhysicalSErrorException N

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

theorem origS_F {E : OPred} {α : Type} {p : M α} (h : OrigS E OEL0S OEL0S p) (hk : PCKeep p) :
    OrigS E OEL0Fetch OEL0Fetch p := by
  refine ⟨⟨h.1.1, fun s m u hu hside => ?_⟩, fun s m u hu hside => h.2 s m u hu.1 hside⟩
  obtain ⟨h1, h2, h3⟩ := h.1.2 s m u hu.1 hside
  refine ⟨h1, fun a t ht => ⟨h2 a t ht, ?_⟩, h3⟩
  show NoGICFetch s (Register._PC.get t.regs)
  rw [hk u a t ht]; exact hu.2

theorem origS_FtoS {E C : OPred} {α : Type} {p : M α} (h : OrigS E OEL0S C p) :
    OrigS E OEL0Fetch C p :=
  origS_weaken p h (fun _ _ _ h => h.1) (fun _ _ _ h => h)

theorem origS_bindF {E C : OPred} {α β : Type} (p : M α) (k : α → M β)
    (hp : OrigS E OEL0S OEL0S p) (hk : PCKeep p) (hf : ∀ a, OrigS E OEL0Fetch C (k a)) :
    OrigS E OEL0Fetch C (p >>= k) :=
  origS_bind OEL0Fetch p k (origS_F hp hk) hf

theorem origS_bindF2 {E C : OPred} {α γ β : Type} (p : M α) (q : α → M γ) (k : γ → M β)
    (hp : OrigS E OEL0S OEL0S (p >>= q)) (hk : PCKeep (p >>= q))
    (hf : ∀ a, OrigS E OEL0Fetch C (k a)) :
    OrigS E OEL0Fetch C (p >>= fun a => q a >>= k) := by
  rw [← bind_assoc]; exact origS_bindF _ _ hp hk hf

theorem newAccDesc_rw (acctype : AccessType) {u t : State} {a : AccessDescriptor}
    (h : NewAccDesc acctype u = .ok a t) : a.read = false ∧ a.write = false := by
  unfold NewAccDesc at h
  obtain ⟨_, v1, h1, h⟩ := ok_bind h
  obtain ⟨w0, v2, h2, h⟩ := ok_bind h
  cases h2
  obtain ⟨w1, v3, h3, h⟩ := ok_bind h
  cases h3
  obtain ⟨w2, v4, h4, h⟩ := ok_bind h
  obtain ⟨w3, v5, h5, h⟩ := ok_bind h
  cases h
  exact ⟨rfl, rfl⟩

def IFetchDesc (a : AccessDescriptor) : Prop :=
  AccInScopeV2 a ∧ a.acctype = .AccessType_IFETCH ∧ a.read = false ∧ a.write = false

theorem createAccDescIFetch_post :
    OrigPost (CreateAccDescIFetch () : M AccessDescriptor) IFetchDesc := by
  intro s m u hu a t h
  unfold CreateAccDescIFetch at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := Builders.newAccDesc_post .AccessType_IFETCH hu h
  obtain ⟨hr, hw⟩ := newAccDesc_rw .AccessType_IFETCH h
  exact ⟨⟨h2, h3, h1 ▸ Or.inr (Or.inl rfl), h4, h5, h6, h7, h8, h9⟩, h1, hr, hw⟩

theorem origS_readPSTATE_bindF {C : OPred} {β : Type} (k : ProcState → M β)
    (hmr : ∀ w, MemReify (k w))
    (hk : ∀ w : ProcState, w.nRW = 0#1 → OrigS OEL0S OEL0Fetch C (k w)) :
    OrigS OEL0S OEL0Fetch C ((readReg Register.PSTATE : M ProcState) >>= k) :=
  origS_bind_post OEL0Fetch _ k (fun w => w.nRW = 0#1)
    (fun s m u a t hu _ h => by
      have h' : (EStateM.Result.ok u.regs.PSTATE u : EStateM.Result _ St ProcState) = .ok a t := h
      cases h'; exact oel0_nrw hu.1.2)
    (origS_F (by o_prove) (by pk_prove)) hmr hk

theorem origS_fetch_bindF {E A B C : OPred} {β : Type} (hAO : OImp A OEL0) (pc : BitVec 64)
    (k : __InstrEnc × BitVec 32 → M β)
    (hf : OrigS E A B (__FetchInstr pc : M (__InstrEnc × BitVec 32)))
    (hmrk : ∀ r, MemReify (k r)) (hk : ∀ i, OrigS E B C (k (.__A64, i))) :
    OrigS E A C ((__FetchInstr pc : M _) >>= k) :=
  origS_bind_post B _ k (fun r => r.1 = .__A64)
    (fun s m u r t hu _ h => EL0.fetch_a64 pc u (el0_of_oel0 (hAO s m u hu)) r t h) hf hmrk
    (fun r hr => by
      obtain ⟨e, i⟩ := r
      simp only at hr
      subst hr
      exact hk i)

theorem origS_readPC_bind {E A B : OPred} {β : Type} (k : BitVec 64 → M β)
    (hmr : MemReify ((PC_read () : M (BitVec 64)) >>= k))
    (hk : ∀ a, OrigS E (fun s m u => A s m u ∧ Register._PC.get u.regs = a) B (k a)) :
    OrigS E A B ((PC_read () : M (BitVec 64)) >>= k) :=
  origS_read_dep _ (fun u => Register._PC.get u.regs) k (fun _ => rfl) hmr hk

macro "fstep" : tactic => `(tactic| refine origS_bindF _ _ (by o_prove) (by pk_prove) (fun _ => ?_))
macro "sstep" : tactic => `(tactic| refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_))

theorem origS_fetchInstrF (pc : BitVec 64) :
    OrigS OEL0S OEL0Fetch OEL0S (__FetchInstr pc : M (__InstrEnc × BitVec 32)) := by
  unfold __FetchInstr
  fstep; fstep; fstep; fstep; fstep
  refine origS_bind_post OEL0Fetch _ _ IFetchDesc
    (fun s m u a t hu _ h => createAccDescIFetch_post s m u hu.1.2 a t h)
    (origS_F (by o_prove) (by pk_prove)) (fun _ => by mr_prove) (fun acc hacc => ?_)
  fstep; fstep
  refine origS_readPSTATE_bindF _ (fun _ => by mr_prove) (fun w hw => ?_)
  rw [ite_cond_eq_true _ _ (by simp [hw])]
  fstep
  refine origS_readPC_bind _ (by mr_prove) (fun a => ?_)
  refine origS_bind OEL0S _ _ (origS_weaken _
    (origS_memSingle_read_ifetch a acc hacc.1 hacc.2.1 hacc.2.2.1 hacc.2.2.2)
    (fun s m u hu => ⟨hu.1.1, hu.2 ▸ hu.1.2⟩) (fun _ _ _ h => h)) (fun _ => by o_prove)


theorem origS_ET {E B : OPred} {α : Type} {p : M α} (h : OrigS E OTT B p) : OrigS E OEL0S B p :=
  origS_weaken p h (fun _ _ _ h => ott_of_oel0 h.2) (fun _ _ _ h => h)

theorem ott_of_F : OImp OEL0Fetch OTT := fun _ _ _ h => ott_of_oel0 h.1.2

variable {real : Type} [SailReal real]

set_option maxHeartbeats 4000000 in
theorem origS_instrExecF (hX : ∀ i, OrigS OEL0S OEL0S OTT (ExecuteA64 (real := real) i : M Unit)) :
    OrigS OEL0S OEL0Fetch OTT (__InstructionExecute (real := real) () : M Unit) := by
  unfold __InstructionExecute
  fstep; fstep
  refine origS_bindF2 (EDSCR_read () : M (BitVec 32))
    (fun w => (EDSCR_write (_update_EDSCR_Type_PipeAdv w 1#1) : M Unit)) _ ?hp ?hk (fun _ => ?_)
  case hp => o_prove
  case hk => pk_prove
  fstep
  dsimp only
  split
  case' isTrue => fstep
  all_goals
    refine origS_bind OTT _ _ ?_ (fun _ => by o_prove)
    refine origS_sailTryCatch ott_of_F _ _ ?_ (fun e _ => by o_prove)
      (fun e he => by simp only [he, Bool.true_or, ite_true, if_true]; exact origS_ET (by o_prove))
    fstep; fstep; fstep; fstep
    refine origS_fetch_bindF (fun _ _ _ h => h.1.2) _ _ (origS_fetchInstrF _) (fun _ => by mr_prove)
      (fun i => ?_)
    dsimp only
    sstep; sstep; sstep; sstep; sstep; sstep; sstep
    exact origS_bind OTT _ _ (origS_decodeExecute (fun _ _ _ h => ott_of_oel0 h.2) i (hX i))
      (fun _ => by o_prove)


set_option maxHeartbeats 4000000 in
theorem origS_topLevelF (hX : ∀ i, OrigS OEL0S OEL0S OTT (ExecuteA64 (real := real) i : M Unit)) :
    OrigS OEL0S OEL0Fetch OTT (__TopLevel (real := real) () : M Unit) := by
  unfold __TopLevel
  fstep; fstep
  split
  · exact origS_FtoS (by o_prove)
  · fstep
    refine origS_sailTryCatch ott_of_F _ _ ?_ (fun e _ => by o_prove)
      (fun e _ => by first | o_prove | exact origS_ET (by o_prove))
    fstep
    split
    · fstep
      dsimp only
      split
      all_goals (repeat (first | exact origS_instrExecF hX | fstep))
    · exact origS_FtoS (by o_prove)


/-- D2758: the top of the cycle from an `OEL0S` state whose current `_PC` fetches off the GIC
(`OEL0Fetch`, D2771/D2782), given the `ExecuteA64` lemma. -/
theorem orig_topLevel_fetch
    (hX : ∀ i, OrigS OEL0S OEL0S OTT (ExecuteA64 (real := real) i : M Unit)) :
    Orig OEL0Fetch OTT (__TopLevel (real := real) () : M Unit) :=
  (origS_topLevelF hX).1


end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
