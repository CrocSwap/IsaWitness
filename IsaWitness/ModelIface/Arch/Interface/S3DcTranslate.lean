/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime

namespace IsaWitness.ModelIface.Arch.S3DcTranslate
set_option autoImplicit false

/-- [F] (D1009): Additive corrected version of `DcTranslate.Open` with the `NonSecureCycle`
hypotheses required for `SecurityStateAtEL EL0 = .SS_NonSecure` on `dcConstruct_run` and
`dcZero_fields`. -/
class Facts : Prop where
  translateAddress_cache : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg},
    DcScope s va acc c → ∀ (size : Int),
      ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
        ∃ o up, Agrees s va acc c o ad ∧
          u.regs = s.regs ∧ u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
          DcEvidence c (memOf s) acc va o up ∧
          (∀ k l, o = .fault k l →
            ad.fault.secondstage = false ∧ ad.fault.gpcf.gpf = .GPCF_None)
  s1Enabled_cache_eq : ∀ {s : State} {r : Regime} {a : AccessDescriptor},
    isV1Regime r = true → DcKind a →
      runVal (AArch64_S1Enabled r a.acctype) s =
      runVal (AArch64_S1Enabled r .AccessType_GPR) s
  dcConstruct_run : ∀ {u : State} (cr : CacheRecord),
    u.regs.PSTATE.EL = EL0 → noAArch32Above u.regs →
    featureAt u.regs .FEAT_AA64EL0 = true → SecurityEncodingValid u.regs →
    u.regs.PSTATE.nRW = 0#1 →
    featureAt u.regs .FEAT_RME = false → haveEL u.regs EL3 = true →
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get u.regs) = 1#1 →
      (∃ acc t, CreateAccDescDC cr u = .ok acc t ∧
        t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧
        acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ DcKind acc ∧
        acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
        acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) ∧
      (∃ acc t, CreateAccDescIC cr u = .ok acc t ∧
        t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧
        acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ DcKind acc ∧
        acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
        acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
  dcZero_fields : ∀ {r : Regs} {acc : AccessDescriptor} {s0 t0 : State},
    s0.regs = r → CreateAccDescDCZero false true s0 = .ok acc t0 →
    r.PSTATE.EL = EL0 → noAArch32Above r →
    featureAt r .FEAT_AA64EL0 = true → SecurityEncodingValid r →
    r.PSTATE.nRW = 0#1 → featureAt r .FEAT_TME = false →
    featureAt r .FEAT_RME = false → haveEL r EL3 = true →
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) = 1#1 →
      acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ DcKind acc ∧
      acc.acctype = .AccessType_DCZero ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false
  offsetKept : ∀ (c : Cfg) (m : PhysMem) (a : Access) (va : BitVec 64)
    (alt : Alt) (pa : Nat) (attrs : Attrs) (ng gp : Bool),
    alt ∈ (translate c m a va).alts → alt.outcome = .ok pa attrs ng gp →
    pa % 2 ^ granuleBits c.tgx = va.toNat % 2 ^ granuleBits c.tgx
  alignBits_toNat_n : ∀ (x : BitVec 64) (n : Nat), 0 < n →
    (Align_bits x n).toNat = x.toNat / n * n
  slice_ne : ∀ (x : BitVec 56) (K : BitVec 40), x.toNat >>> 16 ≠ K.toNat →
    (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x 55 16) == K) = false

end IsaWitness.ModelIface.Arch.S3DcTranslate
