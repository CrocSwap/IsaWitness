/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Cat.Deps

/-!
# EL0 Core Hardware Requirements (`aarch64hwreqs.cat`) (M2)

Hand-ported, line-referenced from `herdtools7` 7.59 (`6a13e0317dd86e475fbda7ace20e49509e2060c3`),
file `herd/libdir/aarch64hwreqs.cat` (lines 56-181), restricted to EL0 core
(non-VMSA, non-ifetch).
-/
namespace IsaWitness.Std.MemModel.Cat

set_option autoImplicit false
@[expose] public section

variable {E : Type} (v : Variant) (ex : CandidateExec E)

/-! ## Tag-check ordering (`aarch64hwreqs.cat:56-60`) -/

/-- `aarch64hwreqs.cat:56-57`: `tc-before` (active when `Tag` events exist). -/
def tcBefore : Rel E :=
  rComp
    (rComp
      (rComp
        (rComp (rIdOn (sInter (sInter ex.Imp ex.Tag) ex.R)) (iicoDataPlus ex))
        (rIdOn ex.B))
      (iicoCtrlPlus ex))
    (rIdOn (sInter ex.Exp ex.M))

/-- `aarch64hwreqs.cat:60`: `let tc-ib = tc-before; [~(Exp & R)]` -/
def tcIb : Rel E :=
  rComp (tcBefore ex) (rIdOn (sCompl (sInter ex.Exp ex.R)))

/-! ## DSB-ordered-before (`aarch64hwreqs.cat:67-73`, EL0) -/

/-- Helper: `[(Exp & R) \ NoRet | domain([Imp & Tag & R]; same-instance; [(Exp & R) \ NoRet])]`
    (`aarch64hwreqs.cat:70,133`). -/
def expRNonNoRet : ESet E :=
  let base := sDiff (sInter ex.Exp ex.R) ex.NoRet
  let tagDom
      := rDom (rComp (rComp (rIdOn (sInter (sInter ex.Imp ex.Tag) ex.R)) ex.sameInstance) (rIdOn
      base))
  sUnion base tagDom

/-- `aarch64hwreqs.cat:67-73` (EL0: no `Imp & TTD` / `Imp & Instr`). -/
def dsbOb : Rel E :=
  let srcFull := sUnion (sUnion ex.M ex.DcCvau) ex.Ic
  rUnion
    (rUnion
      (rComp (rComp (rComp (rIdOn srcFull) ex.po) (rIdOn ex.DSBFull)) ex.po)
      (rComp (rComp (rComp (rIdOn (expRNonNoRet ex)) ex.po) (rIdOn ex.DSBLd)) ex.po))
    (rComp (rComp (rComp (rIdOn (sInter ex.Exp ex.W)) ex.po) (rIdOn ex.DSBSt)) ex.po)

/-! ## IFB-ordered-before (`aarch64hwreqs.cat:76-90`, EL0) -/

/-- `aarch64hwreqs.cat:76-78`: `IFB = ISB | EXC-ENTRY-IFB | EXC-RET-IFB`. -/
def ifbSet : ESet E :=
  let excEntryIfb := if !v.exs || v.eis then ex.ExcEntry else sDiff ex.ExcEntry ex.Svc
  let excRetIfb := if !v.exs || v.eos then ex.ExcRet else sEmpty
  sUnion (sUnion ex.ISB excEntryIfb) excRetIfb

/-- `aarch64hwreqs.cat:80-90` (EL0). -/
def ifbOb : Rel E :=
  let expR := sInter ex.Exp ex.R
  let expM := sInter ex.Exp ex.M
  let ifbPo := rComp (rIdOn (ifbSet v ex)) ex.po
  rUnion
    (rUnion
      (rUnion
        (rComp (rComp (rIdOn expR) (ctrlDep v ex)) ifbPo)
        (rComp (rComp (rIdOn expR) (pickCtrlDep v ex)) ifbPo))
      (rUnion
        (rComp (rComp (rComp (rComp (rIdOn expR) (addrDep v ex)) (rIdOn expM)) ex.po) ifbPo)
        (rComp (rComp (rComp (rComp (rIdOn expR) (pickAddrDep v ex)) (rIdOn expM)) ex.po) ifbPo)))
    (rUnion
      (rUnion
        (rComp (rComp (rComp (rIdOn expR) (pickAddrDep v ex)) (tcIb ex)) ifbPo)
        (rComp (dsbOb ex) ifbPo))
      (rUnion
        (rComp (rComp (rIdOn (sInter (sInter ex.Imp ex.Tag) ex.R)) (tcIb ex)) ifbPo)
        (rComp (rComp (rComp (rComp (rIdOn (sInter (sInter ex.Imp ex.Tag) ex.R)) (tcBefore ex))
            (rIdOn expM)) ex.po) ifbPo)))

/-! ## Dependency-ordered-before (`aarch64hwreqs.cat:93-101`, EL0) -/

/-- Drop an address edge in dob for two scalable reads (QLJPC) or a
non-temporal read destination (C3.2.5 and RVMDYZ). -/
def orderedAddrDep : Rel E :=
  let sc := sInter ex.R (ex.setOf Event.isScalableRead)
  rComp (rDiff (addrDep v ex) (rCart sc sc)) (rIdOn (sCompl ex.NTRead))

/-- `aarch64hwreqs.cat:93-101` (EL0). -/
def dob : Rel E :=
  let expM := sInter ex.Exp ex.M
  let expW := sInter ex.Exp ex.W
  let ctrlDst := sUnion (sUnion expW ex.DcCvau) ex.Ic
  let rOrTagR := sUnion (sInter ex.Exp ex.R) (sInter (sInter ex.Imp ex.Tag) ex.R)
  rUnion
    (rUnion
      (rUnion (orderedAddrDep v ex) (dataDep v ex))
      (rUnion
        (rComp (ctrlDep v ex) (rIdOn ctrlDst))
        (rComp (rComp (rComp (orderedAddrDep v ex) (rIdOn expM)) ex.po) (rIdOn expW))))
    (rUnion
      (rUnion
        (rComp (rComp (rComp (orderedAddrDep v ex) (rIdOn expM)) (lmrs v ex)) (rIdOn rOrTagR))
        (rComp (rComp (rComp (dataDep v ex) (rIdOn expM)) (lmrs v ex)) (rIdOn rOrTagR)))
      (rComp (rComp (rComp (rComp (rIdOn (sInter (sInter ex.Imp ex.Tag) ex.R)) (tcBefore ex))
          (rIdOn expM)) ex.po) (rIdOn expW)))

/-! ## Intrinsically-ordered-before (`aarch64hwreqs.cat:108-112`, EL0) -/

/-- `aarch64hwreqs.cat:108-112` (EL0). -/
def intrOb : Rel E :=
  let expM := sInter ex.Exp ex.M
  rUnion (tcIb ex) (rComp (rComp (rIdOn expM) (iicoOrderPlus ex)) (rIdOn expM))

/-! ## Pick-ordered-before (`aarch64hwreqs.cat:115-119`, EL0) -/

/-- `aarch64hwreqs.cat:115-119` (EL0). -/
def pob : Rel E :=
  let expM := sInter ex.Exp ex.M
  let expW := sInter ex.Exp ex.W
  let dst := sUnion (sUnion expW ex.DcCvau) ex.Ic
  rUnion
    (rUnion
      (rComp (pickAddrDep v ex) (rIdOn dst))
      (pickDataDep v ex))
    (rUnion
      (rComp (pickCtrlDep v ex) (rIdOn dst))
      (rComp (rComp (rComp (pickAddrDep v ex) (rIdOn expM)) ex.po) (rIdOn expW)))

/-! ## Atomic-ordered-before (`aarch64hwreqs.cat:122-125`, EL0) -/

/-- `aarch64hwreqs.cat:122-124` (EL0). -/
def aob : Rel E :=
  let expM := sInter ex.Exp ex.M
  let expRAQ := sUnion (sInter (sInter ex.Exp ex.R) ex.A) (sInter (sInter ex.Exp ex.R) ex.Q)
  rUnion
    (rComp (rComp (rIdOn expM) ex.rmw) (rIdOn expM))
    (rComp (rComp (rComp (rIdOn expM) ex.rmw) (lmrs v ex)) (rIdOn expRAQ))

/-! ## Barrier-ordered-before (`aarch64hwreqs.cat:128-138`, EL0) -/

/-- `aarch64hwreqs.cat:128-138` (EL0). -/
def bob : Rel E :=
  let expM := sInter ex.Exp ex.M
  let expW := sInter ex.Exp ex.W
  let expRA := sInter (sInter ex.Exp ex.R) ex.A
  let expRQ := sInter (sInter ex.Exp ex.R) ex.Q
  let expWL := sInter expW ex.L
  let expMOrTagR := sUnion expM (sInter (sInter ex.Imp ex.Tag) ex.R)
  let amoRan := rRan (rComp (rComp (rIdOn expRA) ex.amo) (rIdOn expWL))
  rUnion
    (rUnion
      (rUnion
        -- lines 129-132: dmb.full
        (rComp (rComp (rComp (rComp (rIdOn expMOrTagR) ex.po) (rIdOn ex.DMBFull)) ex.po) (rIdOn
            expMOrTagR))
        (rUnion
          (rComp (rComp (rComp (rComp (rIdOn expM) ex.po) (rIdOn ex.DMBFull)) ex.po) (rIdOn
              ex.DcCvau))
          (rUnion
            (rComp (rComp (rComp (rComp (rIdOn ex.DcCvau) ex.po) (rIdOn ex.DMBFull)) ex.po) (rIdOn
                expM))
            (rComp (rComp (rComp (rComp (rIdOn ex.DcCvau) ex.po) (rIdOn ex.DMBFull)) ex.po) (rIdOn
                ex.DcCvau)))))
      (rUnion
        -- line 133: dmb.ld
        (rComp (rComp (rComp (rComp (rIdOn (expRNonNoRet ex)) ex.po) (rIdOn ex.DMBLd)) ex.po)
            (rIdOn expMOrTagR))
        -- line 134: dmb.st
        (rComp (rComp (rComp (rComp (rIdOn expW) ex.po) (rIdOn ex.DMBSt)) ex.po) (rIdOn expW))))
    (rUnion
      (rUnion
        -- line 135: [range([Exp & R & A]; amo; [Exp & W & L])]; po; [Exp & M | Imp & Tag & R]
        (rComp (rComp (rIdOn amoRan) ex.po) (rIdOn expMOrTagR))
        -- line 136: [Exp & W & L]; po; [Exp & R & A]
        (rComp (rComp (rIdOn expWL) ex.po) (rIdOn expRA)))
      (rUnion
        -- line 137: [(Exp & R & A) | (Exp & R & Q)]; po; [Exp & M | Imp & Tag & R]
        (rComp (rComp (rIdOn (sUnion expRA expRQ)) ex.po) (rIdOn expMOrTagR))
        -- line 138: [Exp & M | Imp & Tag & R]; po; [Exp & W & L]
        (rComp (rComp (rIdOn expMOrTagR) ex.po) (rIdOn expWL))))

/-! ## Cache-line same-location ordering (`aarch64hwreqs.cat:140-143`, EL0) -/

/-- `aarch64hwreqs.cat:140-143`. -/
def poSclOb : Rel E :=
  let expM := sInter ex.Exp ex.M
  let poScl := rInter ex.po (scl v ex)
  rUnion
    (rUnion
      (rComp (rComp (rIdOn expM) poScl) (rIdOn ex.DcCvau))
      (rComp (rComp (rIdOn ex.DcCvau) poScl) (rIdOn expM)))
    (rComp (rComp (rIdOn ex.DcCvau) poScl) (rIdOn ex.DcCvau))

/-! ## Locally-ordered-before and local-hw-reqs (`aarch64hwreqs.cat:160-181`) -/

/-- One-step generator of `lob` (`aarch64hwreqs.cat:160-173`, EL0). -/
def lobStep : Rel E :=
  rUnion
    (rUnion
      (rUnion (intrOb ex) (poSclOb v ex))
      (rUnion (dsbOb ex) (ifbOb v ex)))
    (rUnion
      (rUnion
        (rUnion (lmws v ex) (rComp (lmws v ex) ex.scaClass))
        (rUnion (dob v ex) (pob v ex)))
      (rUnion (aob v ex) (bob ex)))

/-- `aarch64hwreqs.cat:160-173`: `let rec lob = ... | lob; lob` -/
def lob : Rel E := rPlus (lobStep v ex)

/-- `aarch64hwreqs.cat:175-176`: `let pick-lob = pick-dep; lob; [Exp & W]` -/
def pickLob : Rel E :=
  rComp (rComp (pickDep v ex) (lob v ex)) (rIdOn (sInter ex.Exp ex.W))

/-- `aarch64hwreqs.cat:178-181`: `let rec local-hw-reqs = lob | pick-lob | local-hw-reqs;
    local-hw-reqs` -/
def localHwReqs : Rel E := rPlus (rUnion (lob v ex) (pickLob v ex))

end
end IsaWitness.Std.MemModel.Cat
