/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Proof.SveV1.L.Upper
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF


def tailZL (s : State) := s.regs._Z

source_projection_frame voZL : fun (el : BitVec 2) (off : Int) => voBlock el off using tailZL
source_projection_frame spsrZL : fun (el : BitVec 2) (rec : ExceptionRecord) =>
    spsrBlock el rec using tailZL
source_projection_frame preZL : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (vo : Int) => seg4pre el rec ret vo using tailZL
source_projection_frame headZL : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int) (spsr : BitVec 64) => head5 el rec ret off false false vo spsr using tailZL
exception_tail_success_frame postZL : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int) (spsr : BitVec 64) => post5 el rec ret off false false vo spsr using tailZL

theorem takeBankL (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ a b : State, a.regs = s.regs ∧ MaybeZeroSVEUppers el a = .ok () b ∧
      t.regs._Z = b.regs._Z := by
  obtain ⟨a, b, w, ra, mz, tail, same⟩ := Iesb.takeException_segment el rec ret off s t hc hq e h
  obtain ⟨a', b', vo, v, ps, p, rr, i, j, k, r, run, hv, hp, _, hi, hj, hk, rwk, _⟩ :=
    takeException_cuts_of_segment el rec ret off s hc hq e w ⟨a, b, ra, mz, tail⟩
  have ht : t.regs = w.regs := congrArg Prod.fst same
  refine ⟨a', b', r, run, ?_⟩
  rw [ht, rwk]
  have v1 := voZL el off b'
  have v2 := spsrZL el rec v
  have v3 := preZL el rr ret vo p
  have v4 := headZL el rr ret off vo ps i
  rw [hv] at v1
  rw [hp] at v2
  rw [hi] at v3
  rw [hj] at v4
  exact (postZL el rr ret off vo ps j () k hk).trans
    (Eq.trans v4 (Eq.trans v3 (Eq.trans v2 v1)))


open IsaWitness.Std.Regime

/-- Entry from EL0 at VL=128 keeps each low vector and may clear its upper bits. -/
theorem takeUpperL (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s t : State) (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception)
    (h0 : s.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s.regs)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (ready : ImplementationParametersWellFormed s.regs)
    (len : SimdLength.lengthAt s.regs = 128)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∀ j : Fin 32,
      (t.regs._Z[j]).extractLsb' 0 128 = (s.regs._Z[j]).extractLsb' 0 128 ∧
      (t.regs._Z[j] = s.regs._Z[j] ∨
        t.regs._Z[j] = ((s.regs._Z[j]).extractLsb' 0 128).zeroExtend 2048) := by
  obtain ⟨a, b, r, mz, z⟩ := takeBankL el rec ret off s t hc hq e h
  have upper := upperEntryL el a b (r ▸ h0) (r ▸ no32) (r ▸ aa64) (r ▸ ready) (r ▸ len) mz
  intro j
  rw [z, ← r]
  exact ⟨mz_keeps_v el a b mz j, upper j⟩

end IsaWitness.Std.Exception
