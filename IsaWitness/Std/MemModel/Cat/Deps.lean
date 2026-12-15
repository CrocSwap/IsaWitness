/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Exec

/-!
# EL0 Core Dependencies (`aarch64util.cat`, `aarch64loc.cat`, `aarch64deps.cat`) (M2)

Hand-ported, line-referenced from `herdtools7` 7.59 (`6a13e0317dd86e475fbda7ace20e49509e2060c3`):
- `herd/libdir/aarch64util.cat` (lines 47-51, 135, 138)
- `herd/libdir/aarch64loc.cat` (lines 2, 12-17, 24-26)
- `herd/libdir/aarch64deps.cat` (lines 49-94)

Kernel-only VMSA (`TTD`, `MMU`, `TLBI`) and `ifetch` (`Instr`) sets are omitted
for the EL0 core (empty under `v.vmsa = false` and `v.ifetch = false`), while
keeping the exact EL0 structure for `Exp`, `Tag`, `DC.CVAU`, `IC`, `Rreg`, `Wreg`,
`BCC`, `ADDR`, `DATA`, `lxsx`, `rmw`, and `sm`.
-/
namespace IsaWitness.Std.MemModel.Cat

set_option autoImplicit false
@[expose] public section

variable {E : Type} (v : Variant) (ex : CandidateExec E)

/-! ## Intra-instruction closures (`aarch64util.cat:47-51`) -/

/-- `aarch64util.cat:47`: `let iico_data = iico_data+` -/
def iicoDataPlus : Rel E := rPlus ex.iicoData

/-- `aarch64util.cat:48`: `let iico_ctrl = iico_ctrl+` -/
def iicoCtrlPlus : Rel E := rPlus ex.iicoCtrl

/-- `aarch64util.cat:49`: `let iico_order = iico_order+` -/
def iicoOrderPlus : Rel E := rPlus ex.iicoOrder

/-- `aarch64util.cat:50`: `let ii_addr = [ADDR]; iico_data` -/
def iiAddr : Rel E := rComp (rIdOn ex.ADDR) (iicoDataPlus ex)

/-- `aarch64util.cat:51`: `let ii_data = [DATA]; (iico_data|iico_ctrl)+` -/
def iiData : Rel E :=
  rComp (rIdOn ex.DATA) (rPlus (rUnion (iicoDataPlus ex) (iicoCtrlPlus ex)))

/-! ## Location relations (`aarch64loc.cat:12-26`) -/

/-- `aarch64loc.cat:12`: `let E-valid-PA = M | DC.CVAU | IC` -/
def eValidPA : ESet E := sUnion (sUnion ex.M ex.DcCvau) ex.Ic

/-- `aarch64loc.cat:15-17`: `same-loc` separates normal data accesses from `Tag & M`. -/
def sameLoc : Rel E :=
  let nonTag := sDiff (eValidPA ex) (sInter ex.Tag ex.M)
  let tagM := sInter ex.Tag ex.M
  rUnion
    (rComp (rComp (rIdOn nonTag) (ex.locRel v)) (rIdOn nonTag))
    (rComp (rComp (rIdOn tagM) (ex.locRel v)) (rIdOn tagM))

/-- `aarch64loc.cat:24`: EL0 `scl` (all locations on distinct cache lines; `IC.IALLU*` absent at
    EL0). -/
def scl : Rel E := ex.locRel v

/-! ## Local successors (`aarch64deps.cat:49-58`) -/

/-- `aarch64deps.cat:49-50`: `let lrrs = [Wreg]; (po & same-gpr & ~(intervening(Wreg,(po &
    same-gpr)))); [Rreg]` -/
def lrrs : Rel E :=
  let poGpr := rInter ex.po ex.sameGpr
  rComp (rComp (rIdOn ex.Wreg) (rDiff poGpr (intervening ex.Wreg poGpr))) (rIdOn ex.Rreg)

/-- `aarch64deps.cat:53-54` (EL0): `let lmws = [Exp & M | Imp & Tag & R]; (po & same-loc); [Exp &
    W]` -/
def lmws : Rel E :=
  let src := sUnion (sInter ex.Exp ex.M) (sInter (sInter ex.Imp ex.Tag) ex.R)
  let dst := sInter ex.Exp ex.W
  rComp (rComp (rIdOn src) (rInter ex.po (sameLoc v ex))) (rIdOn dst)

/-- `aarch64deps.cat:58`: `let lmrs = [W]; ((po & same-loc) & ~(intervening(W,(po & same-loc))));
    [R]` -/
def lmrs : Rel E :=
  let poLoc := rInter ex.po (sameLoc v ex)
  rComp (rComp (rIdOn ex.W) (rDiff poLoc (intervening ex.W poLoc))) (rIdOn ex.R)

/-! ## Dependency through registers and memory (`aarch64deps.cat:61-71`) -/

/-- One-step generator of `dtrm` (`aarch64deps.cat:61-65`). -/
def dtrmStep : Rel E :=
  rUnion
    (rUnion
      (rComp (rIdOn (sCompl (rRan ex.lxsx))) (lrrs ex))
      (lmrs v ex))
    (iicoDataPlus ex)

/-- `aarch64deps.cat:61-65`: `let rec dtrm = [~range(lxsx)]; lrrs | lmrs | iico_data | dtrm; dtrm`
    -/
def dtrm : Rel E := rPlus (dtrmStep v ex)

/-- `aarch64deps.cat:69`: `let data = [Exp & R]; dtrm & po; [Rreg]; iico_data & ii_data; [Exp & W]`
    -/
def dataDep : Rel E :=
  rComp
    (rComp
      (rComp
        (rComp (rIdOn (sInter ex.Exp ex.R)) (rInter (dtrm v ex) ex.po))
        (rIdOn ex.Rreg))
      (rInter (iicoDataPlus ex) (iiData ex)))
    (rIdOn (sInter ex.Exp ex.W))

/-- Target set for `addr` and `pick-addr-dep` at EL0 (`aarch64deps.cat:70,83`). -/
def addrDstEL0 : ESet E :=
  sUnion
    (sUnion (sInter ex.Exp ex.M) (sInter (sInter ex.Imp ex.Tag) ex.R))
    (sUnion ex.DcCvau ex.Ic)

/-- `aarch64deps.cat:70`: `let addr = [Exp & R]; dtrm & po; [Rreg]; iico_data & ii_addr; [Exp & M |
    ...]` -/
def addrDep : Rel E :=
  rComp
    (rComp
      (rComp
        (rComp (rIdOn (sInter ex.Exp ex.R)) (rInter (dtrm v ex) ex.po))
        (rIdOn ex.Rreg))
      (rInter (iicoDataPlus ex) (iiAddr ex)))
    (rIdOn (addrDstEL0 ex))

/-- `aarch64deps.cat:71`: `let ctrl = [Exp & R]; dtrm & po; [Rreg]; iico_data; [BCC]; po` -/
def ctrlDep : Rel E :=
  rComp
    (rComp
      (rComp
        (rComp
          (rComp (rIdOn (sInter ex.Exp ex.R)) (rInter (dtrm v ex) ex.po))
          (rIdOn ex.Rreg))
        (iicoDataPlus ex))
      (rIdOn ex.BCC))
    ex.po

/-! ## Pick dependencies (`aarch64deps.cat:74-94`) -/

/-- `aarch64deps.cat:74-77`: `let rec pick-dtrm = dtrm | iico_ctrl | pick-dtrm; pick-dtrm` -/
def pickDtrm : Rel E := rPlus (rUnion (dtrm v ex) (iicoCtrlPlus ex))

/-- `aarch64deps.cat:79-80`: `let pick-basic-dep = [Exp & R]; pick-dtrm` -/
def pickBasicDep : Rel E := rComp (rIdOn (sInter ex.Exp ex.R)) (pickDtrm v ex)

/-- `aarch64deps.cat:82-83`: `let pick-addr-dep = [Exp & R]; pick-dtrm & po; [Rreg]; iico_data &
    ii_addr; [...]` -/
def pickAddrDep : Rel E :=
  rComp
    (rComp
      (rComp
        (rComp (rIdOn (sInter ex.Exp ex.R)) (rInter (pickDtrm v ex) ex.po))
        (rIdOn ex.Rreg))
      (rInter (iicoDataPlus ex) (iiAddr ex)))
    (rIdOn (addrDstEL0 ex))

/-- `aarch64deps.cat:84-85`: `let pick-data-dep = [Exp & R]; pick-dtrm & po; [Rreg]; (iico_data |
    (iico_data; iico_ctrl)) & ii_data; [Exp & W]` -/
def pickDataDep : Rel E :=
  let iico := rUnion (iicoDataPlus ex) (rComp (iicoDataPlus ex) (iicoCtrlPlus ex))
  rComp
    (rComp
      (rComp
        (rComp (rIdOn (sInter ex.Exp ex.R)) (rInter (pickDtrm v ex) ex.po))
        (rIdOn ex.Rreg))
      (rInter iico (iiData ex)))
    (rIdOn (sInter ex.Exp ex.W))

/-- `aarch64deps.cat:86-87`: `let pick-ctrl-dep = [Exp & R]; pick-dtrm & po; [Rreg]; iico_data;
    [BCC]; po` -/
def pickCtrlDep : Rel E :=
  rComp
    (rComp
      (rComp
        (rComp
          (rComp (rIdOn (sInter ex.Exp ex.R)) (rInter (pickDtrm v ex) ex.po))
          (rIdOn ex.Rreg))
        (iicoDataPlus ex))
      (rIdOn ex.BCC))
    ex.po

/-- `aarch64deps.cat:89-94`: `let pick-dep = (pick-basic-dep | pick-addr-dep | pick-data-dep |
    pick-ctrl-dep) & ~same-instance` -/
def pickDep : Rel E :=
  rDiff
    (rUnion
      (rUnion (pickBasicDep v ex) (pickAddrDep v ex))
      (rUnion (pickDataDep v ex) (pickCtrlDep v ex)))
    ex.sameInstance

end
end IsaWitness.Std.MemModel.Cat
