/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.Model.LocFrame.Copy
public import IsaWitness.Std.Base.Regs.GPR

/-!
# DISPRES W3: the wrapper's transfer-register reads

`AArch64_SysRegWrite` reads `X[t]` twice. It writes `X[t] := tempxt` before the dispatch when `tempxt` differs from
the second read. Outside the footprint (`GprFixed`), `ExecInvW` pins `X[t]` to its value at `sX`, so both reads agree.
`ge_xread_pin` hands the continuation that fact.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- The transfer register `t` is outside the footprint `W`. -/
def GprFixed (W : Footprint) (t : Int) : Prop := ∀ i : Fin 31, (i : Nat) = t.toNat → Loc.gpr i ∉ W

/-- `X[t]` (64 bits) in a register file. -/
def xv (r : Regs) (t : Int) : BitVec 64 := if t.toNat = 31 then 0#64 else (r.gpr[t.toNat]?).getD 0

theorem foldl_copy_gpr (before : Regs) (i : Fin 31) :
    ∀ (L : List Loc) (acc : Regs), Loc.gpr i ∉ L →
      (L.foldl (fun r l => l.copy before r) acc).gpr[i] = acc.gpr[i] := by
  intro L
  induction L with
  | nil => intro acc _; rfl
  | cons l rest ih =>
    intro acc hn
    simp only [List.foldl_cons]
    rw [ih _ (fun h => hn (List.mem_cons_of_mem _ h))]
    have hne : l ≠ Loc.gpr i := fun h => hn (h ▸ List.mem_cons_self ..)
    have hov : l.overlaps (Loc.gpr i) = false := by
      cases l <;> simp_all [Loc.overlaps]
    have h := Loc.copy_frame l (Loc.gpr i) hov before acc (Loc.gpr i) (List.mem_singleton_self _)
    generalize l.copy before acc = X at h ⊢
    have h2 := congrArg (fun r : Regs => r.gpr[i]) h
    simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self] at h2
    simpa only [Fin.getElem_fin] using h2.symm

theorem gpr_of_execInvW {W : Footprint} {sX s : State} (hs : ExecInvW W sX s) (i : Fin 31) (hn : Loc.gpr i ∉ W) :
    s.regs.gpr[i] = sX.regs.gpr[i] := by
  have h := congrArg (fun r : Regs => r.gpr[i]) hs.2
  simp only [Footprint.restore] at h
  rw [foldl_copy_gpr sX.regs i W s.regs hn] at h
  exact h

theorem xv_of_execInvW {W : Footprint} {sX s : State} (hs : ExecInvW W sX s) {t : Int} (ht : 0 ≤ t ∧ t ≤ 31)
    (hF : GprFixed W t) : xv s.regs t = xv sX.regs t := by
  unfold xv
  by_cases h31 : t.toNat = 31
  · simp [h31]
  · have hlt : t.toNat < 31 := by omega
    simp only [h31, ↓reduceIte]
    have := gpr_of_execInvW hs ⟨t.toNat, hlt⟩ (hF ⟨t.toNat, hlt⟩ rfl)
    simp only [Fin.getElem_fin] at this
    simp [hlt, this]

theorem xread_run (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (s : State) : X_read t 64 s = .ok (xv s.regs t) s := by
  have h := Regs.x_read64_total_spec t.toNat s (by omega)
  rw [show ((t.toNat : Nat) : Int) = t by omega] at h
  rw [h]; rfl

variable {W : Footprint} {sX : State} {Is Iw E : State → Prop}

/-- A read of `X[t]` from a strong state: outside the footprint its value is `X[t]` at `sX`. -/
theorem ge_xread_pin {ε β : Type} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) {k : BitVec 64 → SailME ε β}
    (hk : ∀ v, (GprFixed W t → v = xv sX.regs t) → GE (ExecInvW W sX) Is Iw E (k v)) :
    GE (ExecInvW W sX) Is Iw E (monadLift (X_read t 64) >>= k) := fun s hs => by
  have hv : GprFixed W t → xv s.regs t = xv sX.regs t := xv_of_execInvW hs ht
  have h := hk _ hv s hs
  have hl : (monadLift (X_read t 64) : SailME ε (BitVec 64)) s = EStateM.Result.ok (Except.ok (xv s.regs t)) s := by
    change (Except.ok <$> X_read t 64 : SailM _) s = _
    simp only [Functor.map, EStateM.map, xread_run t ht s]
  have e : ExceptT.run (monadLift (X_read t 64) >>= k : SailME ε β) s = ExceptT.run (k (xv s.regs t)) s := by
    show EStateM.bind _ _ s = _
    simp only [EStateM.bind, hl]
    rfl
  show RunOK2E Is Iw E (ExceptT.run (monadLift (X_read t 64) >>= k : SailME ε β) s)
  rw [e]; exact h

private theorem gpr_entry_free : ∀ i : Fin 31, ∀ e ∈ Exception.Iesb.entryReadLocs,
    UserView.LocAlg.overlap e (Loc.gpr i) = false := by
  rw [Exception.Iesb.entryReadLocs_eq]; decide +kernel

private theorem gpr_mem_data (i : Fin 31) : Loc.gpr i ∈ s3DataLocs := by
  rw [s3DataLocs_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))

/-- A write of `X[t]` keeps the strong mode when the transfer register is in the footprint. -/
theorem ps_xset_mem (hWd : W.Pairwise Exception.Disj) (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) (v : BitVec 64)
    (hm : ¬ GprFixed W t) : Ps W sX (X_set t 64 v) := fun s hs => by
  have hex : ∃ i : Fin 31, (i : Nat) = t.toNat ∧ Loc.gpr i ∈ W :=
    Classical.byContradiction fun hn => hm fun i hi hmem => hn ⟨i, hi, hmem⟩
  obtain ⟨i, hi, hmem⟩ := hex
  have hlt : t.toNat < 31 := hi ▸ i.isLt
  have e : X_set t 64 v s = .ok () {s with regs := {s.regs with gpr := s.regs.gpr.set t.toNat v hlt}} := by
    have h := Regs.x_write64_spec t.toNat v s hlt
    rwa [show ((t.toNat : Nat) : Int) = t by omega] at h
  rw [e]
  have hiv : (i : Nat) = t.toNat := hi
  let g : State → Regs → Regs := fun _ r => {r with gpr := r.gpr.set i v}
  have hg : ∀ r : Regs, ({r with gpr := r.gpr.set t.toNat v hlt} : Regs) = g s r := by
    intro r; simp only [g]; congr 2; exact hiv.symm
  rw [hg]
  refine execInvW_set W hWd g [Loc.gpr i] (by simpa using hmem) (by simpa using gpr_mem_data i)
    (fun e he l hl => by simp only [List.mem_singleton] at hl; subst hl; exact gpr_entry_free i e he)
    (fun _ => frames_of_copy_gen _ _ (List.pairwise_singleton _ _) (fun rs => ?_)) s hs
  simp only [g, List.foldr, Loc.copy, Fin.getElem_fin, Vector.getElem_set_self]

/-- The wrapper's pre-dispatch block `if tempxt != X[t] then (X[t] := tempxt; restore) else keep`: outside the
footprint the two reads agree (`hpin`), so only the keep branch runs; inside, the write is strong. -/
theorem ge_xblock {ε β γ : Type} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (tempxt : BitVec 64) (hpin : GprFixed W t → tempxt = xv sX.regs t)
    {A : BitVec 64 → SailME ε γ} {B : SailME ε γ} {k : γ → SailME ε β}
    (hA : ∀ w, ¬ GprFixed W t → GE (ExecInvW W sX) (ExecInvW W sX) Iw E (A w))
    (hB : GE (ExecInvW W sX) (ExecInvW W sX) Iw E B)
    (hk : ∀ p, GE (ExecInvW W sX) Is Iw E (k p)) (hle : ∀ s, ExecInvW W sX s → Is s) :
    GE (ExecInvW W sX) Is Iw E (monadLift (X_read t 64) >>= fun w => (if (tempxt != w) = true then A w else B) >>= k) := by
  refine ge_xread_pin t ht (fun w hw => ?_)
  by_cases hF : GprFixed W t
  · have hc : ¬ ((tempxt != w) = true) := by simp [hpin hF, hw hF]
    split
    · exact absurd ‹_› hc
    · exact ge_bind hB hk hle
  · split
    · exact ge_bind (hA w hF) hk hle
    · exact ge_bind hB hk hle

end
end IsaWitness.Std.Cycle.Proof.SysGen
