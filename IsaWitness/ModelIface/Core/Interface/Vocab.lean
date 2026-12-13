module
public import ArmFull.Defs
public import ArmFull.SpecializationV1
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.Vocab ([F], D542/D578)
Model-derived location and kind vocabulary, in namespace `IsaWitness.Std` so that the v10 names
(`IsaWitness.Std.Loc`, ...) are unchanged. Copied verbatim from today's
`IsaWitness/Std/Base/Schema/Defs.lean` (PField..Loc.overlaps, ModelDefect, CallKind, RaiseKind); in
the rewrite it is generated from the model's `Regs`/`Register` enumeration with the model.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.Std
set_option autoImplicit false

/-- The model state (today's `IsaWitness.Std.State`). -/
abbrev State := SequentialState Regs oracleChoiceSource

/-- The state a run ends in, normally or by an exception. -/
def resultState {α : Type} : EStateM.Result (Sail.Error ArmFull.exception) State α → State
  | .ok _ s => s
  | .error _ s => s
inductive PField where
  | D | A | I | F | EXLOCK | PAN | UAO | DIT | TCO | PM | PPEND | BTYPE | ZA | SM | ALLINT | SS
  | IL | EL | nRW | SP | Q | GE | SSBS | IT | J | T | E | M
  deriving DecidableEq, Repr

def PField.width : PField → Nat
  | .D => 1
  | .A => 1
  | .I => 1
  | .F => 1
  | .EXLOCK => 1
  | .PAN => 1
  | .UAO => 1
  | .DIT => 1
  | .TCO => 1
  | .PM => 1
  | .PPEND => 1
  | .BTYPE => 2
  | .ZA => 1
  | .SM => 1
  | .ALLINT => 1
  | .SS => 1
  | .IL => 1
  | .EL => 2
  | .nRW => 1
  | .SP => 1
  | .Q => 1
  | .GE => 4
  | .SSBS => 1
  | .IT => 8
  | .J => 1
  | .T => 1
  | .E => 1
  | .M => 5

def PField.get : (f : PField) → ProcState → BitVec f.width
  | .D, p => p.D
  | .A, p => p.A
  | .I, p => p.I
  | .F, p => p.F
  | .EXLOCK, p => p.EXLOCK
  | .PAN, p => p.PAN
  | .UAO, p => p.UAO
  | .DIT, p => p.DIT
  | .TCO, p => p.TCO
  | .PM, p => p.PM
  | .PPEND, p => p.PPEND
  | .BTYPE, p => p.BTYPE
  | .ZA, p => p.ZA
  | .SM, p => p.SM
  | .ALLINT, p => p.ALLINT
  | .SS, p => p.SS
  | .IL, p => p.IL
  | .EL, p => p.EL
  | .nRW, p => p.nRW
  | .SP, p => p.SP
  | .Q, p => p.Q
  | .GE, p => p.GE
  | .SSBS, p => p.SSBS
  | .IT, p => p.IT
  | .J, p => p.J
  | .T, p => p.T
  | .E, p => p.E
  | .M, p => p.M

def PField.set : (f : PField) → BitVec f.width → ProcState → ProcState
  | .D, v, p => { p with D := v }
  | .A, v, p => { p with A := v }
  | .I, v, p => { p with I := v }
  | .F, v, p => { p with F := v }
  | .EXLOCK, v, p => { p with EXLOCK := v }
  | .PAN, v, p => { p with PAN := v }
  | .UAO, v, p => { p with UAO := v }
  | .DIT, v, p => { p with DIT := v }
  | .TCO, v, p => { p with TCO := v }
  | .PM, v, p => { p with PM := v }
  | .PPEND, v, p => { p with PPEND := v }
  | .BTYPE, v, p => { p with BTYPE := v }
  | .ZA, v, p => { p with ZA := v }
  | .SM, v, p => { p with SM := v }
  | .ALLINT, v, p => { p with ALLINT := v }
  | .SS, v, p => { p with SS := v }
  | .IL, v, p => { p with IL := v }
  | .EL, v, p => { p with EL := v }
  | .nRW, v, p => { p with nRW := v }
  | .SP, v, p => { p with SP := v }
  | .Q, v, p => { p with Q := v }
  | .GE, v, p => { p with GE := v }
  | .SSBS, v, p => { p with SSBS := v }
  | .IT, v, p => { p with IT := v }
  | .J, v, p => { p with J := v }
  | .T, v, p => { p with T := v }
  | .E, v, p => { p with E := v }
  | .M, v, p => { p with M := v }

/-- Top-level register-file fields other than `gpr`, `PSTATE`, `_Z`, `_P` and the banks. -/

inductive RField where
  | «__emulator_termination_opcode» | PMEVCNTSVR_EL1 | SPESampleCounter | SPERecordData | SP_EL3
  | SP_EL2 | SP_EL1 | SP_EL0 | «__mpam_vpmr_max» | «__BranchTaken» | Branchtypetaken
  | «__ThisInstrEnc» | «__SPE_LFSR» | SPESampleOpType | TSTATE | FPSR | FPCR | «_ZT0» | «_ZA»
  | «_FFR» | BTypeCompatible | BTypeNext | RC | PhysicalCount | «_PC» | ShouldAdvanceSS
  | ShouldAdvanceIT | PMULastThresholdValue | PMUEventAccumulator | VariantImplemented | FeatureImpl
  deriving DecidableEq, Repr

/-- A canonical register location. Distinct constructors (and distinct arguments) name disjoint
parts of `Regs`: no GPR or PSTATE alias can appear under another name. -/
inductive Loc where
  | gpr (i : Fin 31)
  | nzcv
  | pstate (f : PField)
  | z (i : Fin 32)
  /-- (v2.3.1) Bits 127:0 of `Z[i]` (the AdvSIMD `V[i]` view). Overlaps `z i`: use it in read and
  write lists, not in a `setRegs` footprint alongside `z i`. -/
  | vlow (i : Fin 32)
  | p (i : Fin 16)
  | field (f : RField)
  | bBitVec_32 (k : Bank_BitVec_32)
  | bVector_BitVec_32_16 (k : Bank_Vector_BitVec_32_16)
  | bVector_BitVec_32_4 (k : Bank_Vector_BitVec_32_4)
  | bVector_BitVec_64_32 (k : Bank_Vector_BitVec_64_32)
  | bBitVec_64 (k : Bank_BitVec_64)
  | bVector_BitVec_64_16 (k : Bank_Vector_BitVec_64_16)
  | bVector_BitVec_64_4 (k : Bank_Vector_BitVec_64_4)
  | bVector_BitVec_32_31 (k : Bank_Vector_BitVec_32_31)
  | bBool (k : Bank_Bool)
  | bInt (k : Bank_Int)
  | bBitVec_1 (k : Bank_BitVec_1)
  | bBitVec_56 (k : Bank_BitVec_56)
  | bBitVec_16 (k : Bank_BitVec_16)
  | bBitVec_4 (k : Bank_BitVec_4)
  | bBitVec_128 (k : Bank_BitVec_128)
  | bVector_Bool_32 (k : Bank_Vector_Bool_32)
  | bVector_BitVec_64_64 (k : Bank_Vector_BitVec_64_64)
  | bOption_InterruptID (k : Bank_Option_InterruptID)
  | bBitVec_8 (k : Bank_BitVec_8)
  | bBitVec_2 (k : Bank_BitVec_2)
  | bVector_BitVec_64_7 (k : Bank_Vector_BitVec_64_7)
  | bSignal (k : Bank_Signal)
  deriving DecidableEq

/-- Bits 127:0 of a `Z` register. -/
def vlowMask : BitVec 2048 := (BitVec.allOnes 128).zeroExtend 2048

/-- `l.copy src dst`: `dst` with location `l` taken from `src`. -/
def Loc.copy : Loc → Regs → Regs → Regs
  | .gpr i, src, dst => { dst with gpr := dst.gpr.set i (src.gpr[i]) }
  | .nzcv, src, dst =>
    { dst with PSTATE := { dst.PSTATE with
        N := src.PSTATE.N, Z := src.PSTATE.Z, C := src.PSTATE.C, V := src.PSTATE.V } }
  | .pstate f, src, dst => { dst with PSTATE := f.set (f.get src.PSTATE) dst.PSTATE }
  | .z i, src, dst => { dst with _Z := dst._Z.set i (src._Z[i]) }
  | .vlow i, src, dst =>
    { dst with _Z := dst._Z.set i ((dst._Z[i] &&& ~~~vlowMask) ||| (src._Z[i] &&& vlowMask)) }
  | .p i, src, dst => { dst with _P := dst._P.set i (src._P[i]) }
  | .field .«__emulator_termination_opcode», src, dst =>
    { dst with __emulator_termination_opcode := src.__emulator_termination_opcode }
  | .field .PMEVCNTSVR_EL1, src, dst => { dst with PMEVCNTSVR_EL1 := src.PMEVCNTSVR_EL1 }
  | .field .SPESampleCounter, src, dst => { dst with SPESampleCounter := src.SPESampleCounter }
  | .field .SPERecordData, src, dst => { dst with SPERecordData := src.SPERecordData }
  | .field .SP_EL3, src, dst => { dst with SP_EL3 := src.SP_EL3 }
  | .field .SP_EL2, src, dst => { dst with SP_EL2 := src.SP_EL2 }
  | .field .SP_EL1, src, dst => { dst with SP_EL1 := src.SP_EL1 }
  | .field .SP_EL0, src, dst => { dst with SP_EL0 := src.SP_EL0 }
  | .field .«__mpam_vpmr_max», src, dst => { dst with __mpam_vpmr_max := src.__mpam_vpmr_max }
  | .field .«__BranchTaken», src, dst => { dst with __BranchTaken := src.__BranchTaken }
  | .field .Branchtypetaken, src, dst => { dst with Branchtypetaken := src.Branchtypetaken }
  | .field .«__ThisInstrEnc», src, dst => { dst with __ThisInstrEnc := src.__ThisInstrEnc }
  | .field .«__SPE_LFSR», src, dst => { dst with __SPE_LFSR := src.__SPE_LFSR }
  | .field .SPESampleOpType, src, dst => { dst with SPESampleOpType := src.SPESampleOpType }
  | .field .TSTATE, src, dst => { dst with TSTATE := src.TSTATE }
  | .field .FPSR, src, dst => { dst with FPSR := src.FPSR }
  | .field .FPCR, src, dst => { dst with FPCR := src.FPCR }
  | .field .«_ZT0», src, dst => { dst with _ZT0 := src._ZT0 }
  | .field .«_ZA», src, dst => { dst with _ZA := src._ZA }
  | .field .«_FFR», src, dst => { dst with _FFR := src._FFR }
  | .field .BTypeCompatible, src, dst => { dst with BTypeCompatible := src.BTypeCompatible }
  | .field .BTypeNext, src, dst => { dst with BTypeNext := src.BTypeNext }
  | .field .RC, src, dst => { dst with RC := src.RC }
  | .field .PhysicalCount, src, dst => { dst with PhysicalCount := src.PhysicalCount }
  | .field .«_PC», src, dst => { dst with _PC := src._PC }
  | .field .ShouldAdvanceSS, src, dst => { dst with ShouldAdvanceSS := src.ShouldAdvanceSS }
  | .field .ShouldAdvanceIT, src, dst => { dst with ShouldAdvanceIT := src.ShouldAdvanceIT }
  | .field .PMULastThresholdValue, src, dst =>
    { dst with PMULastThresholdValue := src.PMULastThresholdValue }
  | .field .PMUEventAccumulator, src, dst =>
    { dst with PMUEventAccumulator := src.PMUEventAccumulator }
  | .field .VariantImplemented, src, dst =>
    { dst with VariantImplemented := src.VariantImplemented }
  | .field .FeatureImpl, src, dst => { dst with FeatureImpl := src.FeatureImpl }
  | .bBitVec_32 k, src, dst =>
    { dst with bank_BitVec_32 := RegMap.set dst.bank_BitVec_32 k (src.bank_BitVec_32 k) }
  | .bVector_BitVec_32_16 k, src, dst =>
    { dst with
      bank_Vector_BitVec_32_16 :=
        RegMap.set dst.bank_Vector_BitVec_32_16 k (src.bank_Vector_BitVec_32_16 k) }
  | .bVector_BitVec_32_4 k, src, dst =>
    { dst with
      bank_Vector_BitVec_32_4 :=
        RegMap.set dst.bank_Vector_BitVec_32_4 k (src.bank_Vector_BitVec_32_4 k) }
  | .bVector_BitVec_64_32 k, src, dst =>
    { dst with
      bank_Vector_BitVec_64_32 :=
        RegMap.set dst.bank_Vector_BitVec_64_32 k (src.bank_Vector_BitVec_64_32 k) }
  | .bBitVec_64 k, src, dst =>
    { dst with bank_BitVec_64 := RegMap.set dst.bank_BitVec_64 k (src.bank_BitVec_64 k) }
  | .bVector_BitVec_64_16 k, src, dst =>
    { dst with
      bank_Vector_BitVec_64_16 :=
        RegMap.set dst.bank_Vector_BitVec_64_16 k (src.bank_Vector_BitVec_64_16 k) }
  | .bVector_BitVec_64_4 k, src, dst =>
    { dst with
      bank_Vector_BitVec_64_4 :=
        RegMap.set dst.bank_Vector_BitVec_64_4 k (src.bank_Vector_BitVec_64_4 k) }
  | .bVector_BitVec_32_31 k, src, dst =>
    { dst with
      bank_Vector_BitVec_32_31 :=
        RegMap.set dst.bank_Vector_BitVec_32_31 k (src.bank_Vector_BitVec_32_31 k) }
  | .bBool k, src, dst => { dst with bank_Bool := RegMap.set dst.bank_Bool k (src.bank_Bool k) }
  | .bInt k, src, dst => { dst with bank_Int := RegMap.set dst.bank_Int k (src.bank_Int k) }
  | .bBitVec_1 k, src, dst =>
    { dst with bank_BitVec_1 := RegMap.set dst.bank_BitVec_1 k (src.bank_BitVec_1 k) }
  | .bBitVec_56 k, src, dst =>
    { dst with bank_BitVec_56 := RegMap.set dst.bank_BitVec_56 k (src.bank_BitVec_56 k) }
  | .bBitVec_16 k, src, dst =>
    { dst with bank_BitVec_16 := RegMap.set dst.bank_BitVec_16 k (src.bank_BitVec_16 k) }
  | .bBitVec_4 k, src, dst =>
    { dst with bank_BitVec_4 := RegMap.set dst.bank_BitVec_4 k (src.bank_BitVec_4 k) }
  | .bBitVec_128 k, src, dst =>
    { dst with bank_BitVec_128 := RegMap.set dst.bank_BitVec_128 k (src.bank_BitVec_128 k) }
  | .bVector_Bool_32 k, src, dst =>
    { dst with
      bank_Vector_Bool_32 := RegMap.set dst.bank_Vector_Bool_32 k (src.bank_Vector_Bool_32 k) }
  | .bVector_BitVec_64_64 k, src, dst =>
    { dst with
      bank_Vector_BitVec_64_64 :=
        RegMap.set dst.bank_Vector_BitVec_64_64 k (src.bank_Vector_BitVec_64_64 k) }
  | .bOption_InterruptID k, src, dst =>
    { dst with
      bank_Option_InterruptID :=
        RegMap.set dst.bank_Option_InterruptID k (src.bank_Option_InterruptID k) }
  | .bBitVec_8 k, src, dst =>
    { dst with bank_BitVec_8 := RegMap.set dst.bank_BitVec_8 k (src.bank_BitVec_8 k) }
  | .bBitVec_2 k, src, dst =>
    { dst with bank_BitVec_2 := RegMap.set dst.bank_BitVec_2 k (src.bank_BitVec_2 k) }
  | .bVector_BitVec_64_7 k, src, dst =>
    { dst with
      bank_Vector_BitVec_64_7 :=
        RegMap.set dst.bank_Vector_BitVec_64_7 k (src.bank_Vector_BitVec_64_7 k) }
  | .bSignal k, src, dst =>
    { dst with bank_Signal := RegMap.set dst.bank_Signal k (src.bank_Signal k) }

/-! ## Register footprints -/

/-- A canonical footprint: the locations a register update may change. -/
abbrev Footprint := List Loc

/-- Copy every footprint location from `before` into `after`. -/
def Footprint.restore (fp : Footprint) (before after : Regs) : Regs := fp.foldl
    (fun r l => l.copy before r) after

/-- `g` changes no location outside `fp`. -/
def Footprint.Frames (fp : Footprint) (g : Regs → Regs) : Prop := ∀ r, fp.restore r (g r) = r

/-- `r` and `r'` agree on every location in `ls`. -/
def Agree (ls : List Loc) (r r' : Regs) : Prop := ∀ l ∈ ls, l.copy r r' = r'

/-- (v2.3.1b) Locations that share register bits: equal locations, and `z i` with `vlow i`.
Locations that do not overlap are disjoint: copying one never changes the other (`Loc.copy_frame`,
Kit/LocFrame). Footprint and read-set comparisons go through this relation, not through syntactic
equality. -/
def Loc.overlaps : Loc → Loc → Bool
  | .z i, .vlow j => i == j
  | .vlow i, .z j => i == j
  | l, l' => l == l'


/-- (v2.5) A model defect: a model-internal error (a failed Sail `assert`) that is reachable on
legal states. It is a named residual outcome of the step, a census FINDING row (an upstream report
candidate), never a readiness atom. -/
inductive ModelDefect where
  /-- LDXP/LDAXP with `sz = 1` (128-bit pair) and `Rt = Rt2`: `Unpredictable_LDPOVERLAP` resolved to
  `Constraint_UNKNOWN` reaches `assert (datasize == 32 || datasize == 64)` with `datasize = 128`
  (`execute_aarch64_instrs_memory_exclusive_pair`; found by l6-2). -/
  | ldxpOverlap128
  deriving DecidableEq, Repr

/-- The source position of the failing assert, as the model reports it. -/
def ModelDefect.msg : ModelDefect → String
  | .ldxpOverlap128 => "sail-inputs/15-instrs64.sail:28984.58-28984.59"

/-- The model's behaviour at a defect: the assertion fails. -/
noncomputable def ModelDefect.run (d : ModelDefect) : SailM Unit := ArmFull.assert false d.msg

/- `PreSail.sail_barrier_ext` logs `reprStr b`; the model's post-pass drops derived `Repr`, so the
barrier types that Base's call vocabulary logs get theirs here, once (lane-c, D578). -/
deriving instance Repr for ArmFull.MBReqDomain, ArmFull.MBReqTypes, ArmFull.DxB, ArmFull.Barrier

/-- (v2.3.1) A finer call key: the constructor of the call (memory and exception calls by their own
constructor). -/
inductive CallKind where
  | read | readP | write | writeP | writePO | atomic | atomicRCW | tagRead | tagWrite | load64B
  | store64B
  | store64BRet | setExclusive | exclusivePass | gcsPush | gcsPop
  | callSupervisor | softwareBreakpoint | spAlignmentFault | branchTargetException | undefinedFault
  | systemAccessTrap | fpAccessTrap | takeException | checkSupervisorTrap
  | barrier | barrierExt | sys | profile
  | debug | failDsbTransaction | sysInstr128 | timedWait
  /-- (v2.5) -/
  | pac | query
  /-- (v2.5) -/
  | alignmentAbort | defect (d : ModelDefect)
  /-- (v2.5b) EL0 system operations; `sys` is the privileged selector forms only. -/
  | userSys
  deriving DecidableEq, Repr

/-- (v2.5) The kind of an exception a program raises: the constructor of the model's `exception`. -/
inductive RaiseKind where
  | undefined | see | implDef | reservedEncoding | exceptionTaken | unpredictable
  | constrainedUnpredictable | sError
  deriving DecidableEq, Repr

def RaiseKind.of : exception → RaiseKind
  | .Error_Undefined _ => .undefined
  | .Error_See _ => .see
  | .Error_ImplementationDefined _ => .implDef
  | .Error_ReservedEncoding _ => .reservedEncoding
  | .Error_ExceptionTaken _ => .exceptionTaken
  | .Error_Unpredictable _ => .unpredictable
  | .Error_ConstrainedUnpredictable _ => .constrainedUnpredictable
  | .Error_SError _ => .sError

def RaiseKind.all : List RaiseKind :=
  [.undefined, .see, .implDef, .reservedEncoding, .exceptionTaken, .unpredictable,
      .constrainedUnpredictable, .sError]

end IsaWitness.Std
