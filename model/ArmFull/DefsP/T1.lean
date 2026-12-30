module public import ArmFull.DefsP.T0_0
public import ArmFull.DefsP.T0_1
public import ArmFull.DefsP.T0_2
public import ArmFull.DefsP.T0_3 set_option backward.proofsInPublic true @[expose] public section
open PreSail

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ConcurrencyInterfaceV1

namespace ArmFull

variable {real : Type} [Sail.SailReal real]
open option signal exception Feature ArchVersion Signal SecurityState PrivilegeLevel InstrSet DSBAlias WFxType ExceptionalOccurrenceTargetState PARTIDspaceType AccessType MemOp VARange MemAtomicOp CacheOp CacheOpScope CacheType CachePASpace MemType DeviceType Shareability MemTagType PASpace GPCF Fault ErrorState MBReqDomain MBReqTypes PrefetchHint Unpredictable Constraint RestrictType FPExc FPRounding FPType BranchType InterruptID Exception TranslationStage ATAccess Regime TGx DescriptorType SDFType SVECmp SMEExceptionType GCSInstruction MOPSStage TMFailure PGSe TimeStamp OpType CountOp ExtendType FPMaxMinOp FPUnaryOp FPConvOp MoveWideOp ShiftType LogicalOp SystemHintOp PSTATEField TLBILevel TLBIOp TLBIMemAttr VBitOp CompareOp ImmediateOp ReduceOp CrossTriggerIn __InstrEnc SRType VCGEType VFPNegMul VCGTtype VBitOps arm_acc_type BarrierExt

structure MPAMinfo where
  mpam_sp : PARTIDspaceType
  partid : PARTIDtype
  pmg : PMGtype
  deriving BEq, Inhabited

structure AccessDescriptor where
  acctype : AccessType
  el : (BitVec 2)
  ss : SecurityState
  acqsc : Bool
  acqpc : Bool
  relsc : Bool
  limitedordered : Bool
  exclusive : Bool
  atomicop : Bool
  modop : MemAtomicOp
  nontemporal : Bool
  read : Bool
  write : Bool
  cacheop : CacheOp
  opscope : CacheOpScope
  cachetype : CacheType
  pan : Bool
  transactional : Bool
  nonfault : Bool
  firstfault : Bool
  first : Bool
  contiguous : Bool
  streamingsve : Bool
  ls64 : Bool
  mops : Bool
  rcw : Bool
  rcws : Bool
  toplevel : Bool
  varange : VARange
  a32lsmd : Bool
  tagchecked : Bool
  tagaccess : Bool
  mpam : MPAMinfo
  noret : Bool
  deriving BEq, Inhabited

structure MemoryAttributes where
  memtype : MemType
  device : DeviceType
  inner : MemAttrHints
  outer : MemAttrHints
  shareability : Shareability
  tags : MemTagType
  notagaccess : Bool
  xs : (BitVec 1)
  deriving BEq, Inhabited

structure FullAddress where
  paspace : PASpace
  address : (BitVec 56)
  deriving BEq, Inhabited

structure GPCFRecord where
  gpf : GPCF
  level : Int
  deriving BEq, Inhabited

structure FaultRecord where
  statuscode : Fault
  access : AccessDescriptor
  ipaddress : FullAddress
  gpcf : GPCFRecord
  paddress : FullAddress
  gpcfs2walk : Bool
  s2fs1walk : Bool
  write : Bool
  s1tagnotdata : Bool
  tagaccess : Bool
  level : Int
  extflag : (BitVec 1)
  secondstage : Bool
  assuredonly : Bool
  toplevel : Bool
  overlay : Bool
  dirtybit : Bool
  domain : (BitVec 4)
  merrorstate : ErrorState
  debugmoe : (BitVec 4)
  deriving BEq, Inhabited

structure PhysMemRetStatus where
  statuscode : Fault
  extflag : (BitVec 1)
  merrorstate : ErrorState
  store64bstatus : (BitVec 64)
  deriving BEq, Inhabited

structure CacheRecord where
  acctype : AccessType
  cacheop : CacheOp
  opscope : CacheOpScope
  cachetype : CacheType
  regval : (BitVec 64)
  paddress : FullAddress
  vaddress : (BitVec 64)
  setnum : Int
  waynum : Int
  level : Int
  shareability : Shareability
  translated : Bool
  is_vmid_valid : Bool
  vmid : (BitVec 16)
  is_asid_valid : Bool
  asid : (BitVec 16)
  security : SecurityState
  cpas : CachePASpace
  deriving BEq, Inhabited

structure ExecutionCntxt where
  is_vmid_valid : Bool
  all_vmid : Bool
  vmid : (BitVec 16)
  is_asid_valid : Bool
  all_asid : Bool
  asid : (BitVec 16)
  target_el : (BitVec 2)
  security : SecurityState
  restriction : RestrictType
  deriving BEq, Inhabited

structure ExceptionRecord where
  exceptype : Exception
  syndrome : (BitVec 25)
  syndrome2 : (BitVec 24)
  paddress : FullAddress
  vaddress : (BitVec 64)
  ipavalid : Bool
  pavalid : Bool
  NS : (BitVec 1)
  ipaddress : (BitVec 56)
  trappedsyscallinst : Bool
  deriving BEq, Inhabited

structure TTWState where
  istable : Bool
  level : Int
  baseaddress : FullAddress
  contiguous : (BitVec 1)
  s1assured : Bool
  s2assuredonly : (BitVec 1)
  disch : (BitVec 1)
  nG : (BitVec 1)
  guardedpage : (BitVec 1)
  sdftype : SDFType
  domain : (BitVec 4)
  memattrs : MemoryAttributes
  permissions : Permissions
  deriving BEq, Inhabited

structure S1TTWParams where
  ha : (BitVec 1)
  hd : (BitVec 1)
  tbi : (BitVec 1)
  tbid : (BitVec 1)
  nfd : (BitVec 1)
  e0pd : (BitVec 1)
  d128 : (BitVec 1)
  aie : (BitVec 1)
  mair2 : MAIRType
  ds : (BitVec 1)
  ps : (BitVec 3)
  txsz : (BitVec 6)
  epan : (BitVec 1)
  dct : (BitVec 1)
  nv1 : (BitVec 1)
  cmow : (BitVec 1)
  pnch : (BitVec 1)
  disch : (BitVec 1)
  haft : (BitVec 1)
  mtx : (BitVec 1)
  skl : (BitVec 2)
  pie : (BitVec 1)
  pir : S1PIRType
  pire0 : S1PIRType
  emec : (BitVec 1)
  amec : (BitVec 1)
  t0sz : (BitVec 3)
  t1sz : (BitVec 3)
  uwxn : (BitVec 1)
  tgx : TGx
  irgn : (BitVec 2)
  orgn : (BitVec 2)
  sh : (BitVec 2)
  hpd : (BitVec 1)
  ee : (BitVec 1)
  wxn : (BitVec 1)
  ntlsmd : (BitVec 1)
  dc : (BitVec 1)
  sif : (BitVec 1)
  mair : MAIRType
  deriving BEq, Inhabited

structure S2TTWParams where
  ha : (BitVec 1)
  hd : (BitVec 1)
  sl2 : (BitVec 1)
  ds : (BitVec 1)
  d128 : (BitVec 1)
  sw : (BitVec 1)
  nsw : (BitVec 1)
  sa : (BitVec 1)
  nsa : (BitVec 1)
  ps : (BitVec 3)
  txsz : (BitVec 6)
  fwb : (BitVec 1)
  cmow : (BitVec 1)
  skl : (BitVec 2)
  s2pie : (BitVec 1)
  s2pir : S2PIRType
  tl0 : (BitVec 1)
  tl1 : (BitVec 1)
  assuredonly : (BitVec 1)
  haft : (BitVec 1)
  emec : (BitVec 1)
  s : (BitVec 1)
  t0sz : (BitVec 4)
  tgx : TGx
  sl0 : (BitVec 2)
  irgn : (BitVec 2)
  orgn : (BitVec 2)
  sh : (BitVec 2)
  ee : (BitVec 1)
  ptw : (BitVec 1)
  vm : (BitVec 1)
  deriving BEq, Inhabited

structure TLBContext where
  ss : SecurityState
  regime : Regime
  vmid : (BitVec 16)
  asid : (BitVec 16)
  nG : (BitVec 1)
  ipaspace : PASpace
  includes_s1_name : Bool
  includes_s2_name : Bool
  includes_gpt_name : Bool
  ia : (BitVec 64)
  tg : TGx
  cnp : (BitVec 1)
  level : Int
  isd128 : Bool
  xs : (BitVec 1)
  deriving BEq, Inhabited

structure TLBRecord where
  context : TLBContext
  walkstate : TTWState
  blocksize : Int
  contigsize : Int
  s1descriptor : (BitVec 128)
  s2descriptor : (BitVec 128)
  deriving BEq, Inhabited

structure AddressDescriptor where
  fault : FaultRecord
  memattrs : MemoryAttributes
  paddress : FullAddress
  tlbcontext : TLBContext
  s1assured : Bool
  s2fs1mro : Bool
  mecid : (BitVec 16)
  vaddress : (BitVec 64)
  deriving BEq, Inhabited

structure TranslationInfo where
  regime : Regime
  vmid : (Option (BitVec 16))
  asid : (Option (BitVec 16))
  va : (BitVec 64)
  s1level : (Option Int)
  s2info : (Option ((BitVec 64) × Int))
  s1params : (Option S1TTWParams)
  s2params : (Option S2TTWParams)
  memattrs : MemoryAttributes
  deriving BEq, Inhabited

structure TranslationStartInfo where
  ss : SecurityState
  regime : Regime
  vmid : (BitVec 16)
  asid : (BitVec 16)
  va : (BitVec 64)
  cnp : (BitVec 1)
  accdesc : AccessDescriptor
  size : Int
  deriving BEq, Inhabited

structure TLBIRecord where
  op : TLBIOp
  from_aarch64 : Bool
  security : SecurityState
  regime : Regime
  vmid : (BitVec 16)
  asid : (BitVec 16)
  level : TLBILevel
  attr : TLBIMemAttr
  ipaspace : PASpace
  address : (BitVec 64)
  end_address_name : (BitVec 64)
  d64 : Bool
  d128 : Bool
  ttl : (BitVec 4)
  tg : (BitVec 2)
  deriving BEq, Inhabited

structure TLBLine where
  tlbrecord : TLBRecord
  valid_name : Bool
  deriving BEq, Inhabited

structure GPTTLBLine where
  gpt_entry : GPTEntry
  valid_name : Bool
  deriving BEq, Inhabited

structure TLBIInfo where
  rec' : TLBIRecord
  shareability : Shareability
  deriving BEq, Inhabited

structure DxB where
  domain : MBReqDomain
  types : MBReqTypes
  nXS : Bool
  deriving BEq, Inhabited

inductive Barrier where
  | Barrier_DSB (_ : DxB)
  | Barrier_DMB (_ : DxB)
  | Barrier_ISB (_ : Unit)
  | Barrier_SSBB (_ : Unit)
  | Barrier_PSSBB (_ : Unit)
  | Barrier_SB (_ : Unit)
  deriving Inhabited, BEq
  open Barrier

/-! Fork (structured registers): 1401 registers = gpr : Vector (BitVec 64) 31 + 34 named fields + 22 banks (BitVec_32:406, Vector_BitVec_32_16:8, Vector_BitVec_32_4:8, Vector_BitVec_64_32:7, BitVec_64:465, Vector_BitVec_64_16:6, Vector_BitVec_64_4:11, Vector_BitVec_32_31:2, Bool:331, Int:28, BitVec_1:2, BitVec_56:16, BitVec_16:4, BitVec_4:7, BitVec_128:8, Vector_Bool_32:3, Vector_BitVec_64_64:7, Option_InterruptID:2, BitVec_8:2, BitVec_2:3, Vector_BitVec_64_7:2, Signal:8). -/

/-- Register bank of type `(Option InterruptID)` (2 registers). -/
inductive Bank_Option_InterruptID : Type where
  | __GIC_Pending
  | __GIC_Active
  deriving DecidableEq

/-- Register bank of type `Signal` (8 registers). -/
inductive Bank_Signal : Type where
  | RTPIDEN
  | RLPIDEN
  | SPNIDEN
  | SPIDEN
  | NIDEN
  | DBGEN
  | CP15SDISABLE2
  | CP15SDISABLE
  deriving DecidableEq

/-- The register file: named fields for the architectural core and for singly-typed registers,
one total map per bank of same-typed registers. -/
structure Regs : Type where
  gpr : Vector (BitVec 64) 31
  __emulator_termination_opcode : (Option (BitVec 32))
  PMEVCNTSVR_EL1 : (Vector (BitVec 64) 31)
  SPESampleCounter : (Vector Int 32)
  SPERecordData : (Vector (BitVec 8) 64)
  SP_EL3 : (BitVec 64)
  SP_EL2 : (BitVec 64)
  SP_EL1 : (BitVec 64)
  SP_EL0 : (BitVec 64)
  __mpam_vpmr_max : (BitVec 3)
  __BranchTaken : Bool
  Branchtypetaken : BranchType
  __ThisInstrEnc : __InstrEnc
  __SPE_LFSR : (BitVec 24)
  SPESampleOpType : OpType
  TSTATE : TMState
  FPSR : (BitVec 64)
  FPCR : (BitVec 64)
  _ZT0 : (BitVec 512)
  _ZA : (Vector (BitVec 2048) 256)
  _FFR : (BitVec 256)
  _P : (Vector (BitVec 256) 16)
  _Z : (Vector (BitVec 2048) 32)
  BTypeCompatible : Bool
  BTypeNext : (BitVec 2)
  RC : (Vector (BitVec 64) 5)
  PhysicalCount : (BitVec 88)
  _PC : (BitVec 64)
  ShouldAdvanceSS : Bool
  ShouldAdvanceIT : Bool
  PSTATE : ProcState
  PMULastThresholdValue : (Vector Bool 31)
  PMUEventAccumulator : (Vector Int 31)
  VariantImplemented : (Vector Bool 16)
  FeatureImpl : (Vector Bool 259)
  bank_BitVec_32 : RegMap Bank_BitVec_32 (BitVec 32)
  bank_Vector_BitVec_32_16 : RegMap Bank_Vector_BitVec_32_16 (Vector (BitVec 32) 16)
  bank_Vector_BitVec_32_4 : RegMap Bank_Vector_BitVec_32_4 (Vector (BitVec 32) 4)
  bank_Vector_BitVec_64_32 : RegMap Bank_Vector_BitVec_64_32 (Vector (BitVec 64) 32)
  bank_BitVec_64 : RegMap Bank_BitVec_64 (BitVec 64)
  bank_Vector_BitVec_64_16 : RegMap Bank_Vector_BitVec_64_16 (Vector (BitVec 64) 16)
  bank_Vector_BitVec_64_4 : RegMap Bank_Vector_BitVec_64_4 (Vector (BitVec 64) 4)
  bank_Vector_BitVec_32_31 : RegMap Bank_Vector_BitVec_32_31 (Vector (BitVec 32) 31)
  bank_Bool : RegMap Bank_Bool Bool
  bank_Int : RegMap Bank_Int Int
  bank_BitVec_1 : RegMap Bank_BitVec_1 (BitVec 1)
  bank_BitVec_56 : RegMap Bank_BitVec_56 (BitVec 56)
  bank_BitVec_16 : RegMap Bank_BitVec_16 (BitVec 16)
  bank_BitVec_4 : RegMap Bank_BitVec_4 (BitVec 4)
  bank_BitVec_128 : RegMap Bank_BitVec_128 (BitVec 128)
  bank_Vector_Bool_32 : RegMap Bank_Vector_Bool_32 (Vector Bool 32)
  bank_Vector_BitVec_64_64 : RegMap Bank_Vector_BitVec_64_64 (Vector (BitVec 64) 64)
  bank_Option_InterruptID : RegMap Bank_Option_InterruptID (Option InterruptID)
  bank_BitVec_8 : RegMap Bank_BitVec_8 (BitVec 8)
  bank_BitVec_2 : RegMap Bank_BitVec_2 (BitVec 2)
  bank_Vector_BitVec_64_7 : RegMap Bank_Vector_BitVec_64_7 (Vector (BitVec 64) 7)
  bank_Signal : RegMap Bank_Signal Signal
  deriving Inhabited

namespace Regs

/-- Typed reference to element `i` of the register vector `gpr` (R0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11 R12 R13 R14 R15 R16 R17 R18 R19 R20 R21 R22 R23 R24 R25 R26 R27 R28 R29 R30). -/
def ref_gpr (i : Nat) (h : i < 31) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) where
  get r := r.gpr[i]'h
  set v r := { r with gpr := r.gpr.set i v h }
@[simp] theorem ref_gpr_get (i : Nat) (h : i < 31) (r : Regs) : (ref_gpr i h).get r = r.gpr[i]'h := rfl
@[simp] theorem ref_gpr_set (i : Nat) (h : i < 31) (v : (BitVec 64)) (r : Regs) :
    (ref_gpr i h).set v r = { r with gpr := r.gpr.set i v h } := rfl
@[simp] theorem ref_gpr_get_set_same (i : Nat) (h : i < 31) (v : (BitVec 64)) (r : Regs) :
    (ref_gpr i h).get ((ref_gpr i h).set v r) = v := Vector.getElem_set_self h
@[simp] theorem ref_gpr_get_set_ne {i i' : Nat} (h : i < 31) (h' : i' < 31) (v : (BitVec 64)) (r : Regs) (hne : i' ≠ i) :
    (ref_gpr i' h').get ((ref_gpr i h).set v r) = (ref_gpr i' h').get r :=
  Vector.getElem_set_ne h h' (Ne.symm hne)

/-- Typed reference to register `k` of bank `BitVec_32`. -/
def ref_BitVec_32 (k : Bank_BitVec_32) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) where
  get r := r.bank_BitVec_32 k
  set v r := { r with bank_BitVec_32 := RegMap.set r.bank_BitVec_32 k v }
@[simp] theorem ref_BitVec_32_get (k : Bank_BitVec_32) (r : Regs) : (ref_BitVec_32 k).get r = r.bank_BitVec_32 k := rfl
@[simp] theorem ref_BitVec_32_set (k : Bank_BitVec_32) (v : (BitVec 32)) (r : Regs) :
    (ref_BitVec_32 k).set v r = { r with bank_BitVec_32 := RegMap.set r.bank_BitVec_32 k v } := rfl
@[simp] theorem ref_BitVec_32_get_set_same (k : Bank_BitVec_32) (v : (BitVec 32)) (r : Regs) :
    (ref_BitVec_32 k).get ((ref_BitVec_32 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_BitVec_32_get_set_ne {k k' : Bank_BitVec_32} (v : (BitVec 32)) (r : Regs) (h : k' ≠ k) :
    (ref_BitVec_32 k').get ((ref_BitVec_32 k).set v r) = (ref_BitVec_32 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Vector_BitVec_32_16`. -/
def ref_Vector_BitVec_32_16 (k : Bank_Vector_BitVec_32_16) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 32) 16) where
  get r := r.bank_Vector_BitVec_32_16 k
  set v r := { r with bank_Vector_BitVec_32_16 := RegMap.set r.bank_Vector_BitVec_32_16 k v }
@[simp] theorem ref_Vector_BitVec_32_16_get (k : Bank_Vector_BitVec_32_16) (r : Regs) : (ref_Vector_BitVec_32_16 k).get r = r.bank_Vector_BitVec_32_16 k := rfl
@[simp] theorem ref_Vector_BitVec_32_16_set (k : Bank_Vector_BitVec_32_16) (v : (Vector (BitVec 32) 16)) (r : Regs) :
    (ref_Vector_BitVec_32_16 k).set v r = { r with bank_Vector_BitVec_32_16 := RegMap.set r.bank_Vector_BitVec_32_16 k v } := rfl
@[simp] theorem ref_Vector_BitVec_32_16_get_set_same (k : Bank_Vector_BitVec_32_16) (v : (Vector (BitVec 32) 16)) (r : Regs) :
    (ref_Vector_BitVec_32_16 k).get ((ref_Vector_BitVec_32_16 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Vector_BitVec_32_16_get_set_ne {k k' : Bank_Vector_BitVec_32_16} (v : (Vector (BitVec 32) 16)) (r : Regs) (h : k' ≠ k) :
    (ref_Vector_BitVec_32_16 k').get ((ref_Vector_BitVec_32_16 k).set v r) = (ref_Vector_BitVec_32_16 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Vector_BitVec_32_4`. -/
def ref_Vector_BitVec_32_4 (k : Bank_Vector_BitVec_32_4) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 32) 4) where
  get r := r.bank_Vector_BitVec_32_4 k
  set v r := { r with bank_Vector_BitVec_32_4 := RegMap.set r.bank_Vector_BitVec_32_4 k v }
@[simp] theorem ref_Vector_BitVec_32_4_get (k : Bank_Vector_BitVec_32_4) (r : Regs) : (ref_Vector_BitVec_32_4 k).get r = r.bank_Vector_BitVec_32_4 k := rfl
@[simp] theorem ref_Vector_BitVec_32_4_set (k : Bank_Vector_BitVec_32_4) (v : (Vector (BitVec 32) 4)) (r : Regs) :
    (ref_Vector_BitVec_32_4 k).set v r = { r with bank_Vector_BitVec_32_4 := RegMap.set r.bank_Vector_BitVec_32_4 k v } := rfl
@[simp] theorem ref_Vector_BitVec_32_4_get_set_same (k : Bank_Vector_BitVec_32_4) (v : (Vector (BitVec 32) 4)) (r : Regs) :
    (ref_Vector_BitVec_32_4 k).get ((ref_Vector_BitVec_32_4 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Vector_BitVec_32_4_get_set_ne {k k' : Bank_Vector_BitVec_32_4} (v : (Vector (BitVec 32) 4)) (r : Regs) (h : k' ≠ k) :
    (ref_Vector_BitVec_32_4 k').get ((ref_Vector_BitVec_32_4 k).set v r) = (ref_Vector_BitVec_32_4 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Vector_BitVec_64_32`. -/
def ref_Vector_BitVec_64_32 (k : Bank_Vector_BitVec_64_32) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 32) where
  get r := r.bank_Vector_BitVec_64_32 k
  set v r := { r with bank_Vector_BitVec_64_32 := RegMap.set r.bank_Vector_BitVec_64_32 k v }
@[simp] theorem ref_Vector_BitVec_64_32_get (k : Bank_Vector_BitVec_64_32) (r : Regs) : (ref_Vector_BitVec_64_32 k).get r = r.bank_Vector_BitVec_64_32 k := rfl
@[simp] theorem ref_Vector_BitVec_64_32_set (k : Bank_Vector_BitVec_64_32) (v : (Vector (BitVec 64) 32)) (r : Regs) :
    (ref_Vector_BitVec_64_32 k).set v r = { r with bank_Vector_BitVec_64_32 := RegMap.set r.bank_Vector_BitVec_64_32 k v } := rfl
@[simp] theorem ref_Vector_BitVec_64_32_get_set_same (k : Bank_Vector_BitVec_64_32) (v : (Vector (BitVec 64) 32)) (r : Regs) :
    (ref_Vector_BitVec_64_32 k).get ((ref_Vector_BitVec_64_32 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Vector_BitVec_64_32_get_set_ne {k k' : Bank_Vector_BitVec_64_32} (v : (Vector (BitVec 64) 32)) (r : Regs) (h : k' ≠ k) :
    (ref_Vector_BitVec_64_32 k').get ((ref_Vector_BitVec_64_32 k).set v r) = (ref_Vector_BitVec_64_32 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `BitVec_64`. -/
def ref_BitVec_64 (k : Bank_BitVec_64) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 64) where
  get r := r.bank_BitVec_64 k
  set v r := { r with bank_BitVec_64 := RegMap.set r.bank_BitVec_64 k v }
@[simp] theorem ref_BitVec_64_get (k : Bank_BitVec_64) (r : Regs) : (ref_BitVec_64 k).get r = r.bank_BitVec_64 k := rfl
@[simp] theorem ref_BitVec_64_set (k : Bank_BitVec_64) (v : (BitVec 64)) (r : Regs) :
    (ref_BitVec_64 k).set v r = { r with bank_BitVec_64 := RegMap.set r.bank_BitVec_64 k v } := rfl
@[simp] theorem ref_BitVec_64_get_set_same (k : Bank_BitVec_64) (v : (BitVec 64)) (r : Regs) :
    (ref_BitVec_64 k).get ((ref_BitVec_64 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_BitVec_64_get_set_ne {k k' : Bank_BitVec_64} (v : (BitVec 64)) (r : Regs) (h : k' ≠ k) :
    (ref_BitVec_64 k').get ((ref_BitVec_64 k).set v r) = (ref_BitVec_64 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Vector_BitVec_64_16`. -/
def ref_Vector_BitVec_64_16 (k : Bank_Vector_BitVec_64_16) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 16) where
  get r := r.bank_Vector_BitVec_64_16 k
  set v r := { r with bank_Vector_BitVec_64_16 := RegMap.set r.bank_Vector_BitVec_64_16 k v }
@[simp] theorem ref_Vector_BitVec_64_16_get (k : Bank_Vector_BitVec_64_16) (r : Regs) : (ref_Vector_BitVec_64_16 k).get r = r.bank_Vector_BitVec_64_16 k := rfl
@[simp] theorem ref_Vector_BitVec_64_16_set (k : Bank_Vector_BitVec_64_16) (v : (Vector (BitVec 64) 16)) (r : Regs) :
    (ref_Vector_BitVec_64_16 k).set v r = { r with bank_Vector_BitVec_64_16 := RegMap.set r.bank_Vector_BitVec_64_16 k v } := rfl
@[simp] theorem ref_Vector_BitVec_64_16_get_set_same (k : Bank_Vector_BitVec_64_16) (v : (Vector (BitVec 64) 16)) (r : Regs) :
    (ref_Vector_BitVec_64_16 k).get ((ref_Vector_BitVec_64_16 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Vector_BitVec_64_16_get_set_ne {k k' : Bank_Vector_BitVec_64_16} (v : (Vector (BitVec 64) 16)) (r : Regs) (h : k' ≠ k) :
    (ref_Vector_BitVec_64_16 k').get ((ref_Vector_BitVec_64_16 k).set v r) = (ref_Vector_BitVec_64_16 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Vector_BitVec_64_4`. -/
def ref_Vector_BitVec_64_4 (k : Bank_Vector_BitVec_64_4) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 4) where
  get r := r.bank_Vector_BitVec_64_4 k
  set v r := { r with bank_Vector_BitVec_64_4 := RegMap.set r.bank_Vector_BitVec_64_4 k v }
@[simp] theorem ref_Vector_BitVec_64_4_get (k : Bank_Vector_BitVec_64_4) (r : Regs) : (ref_Vector_BitVec_64_4 k).get r = r.bank_Vector_BitVec_64_4 k := rfl
@[simp] theorem ref_Vector_BitVec_64_4_set (k : Bank_Vector_BitVec_64_4) (v : (Vector (BitVec 64) 4)) (r : Regs) :
    (ref_Vector_BitVec_64_4 k).set v r = { r with bank_Vector_BitVec_64_4 := RegMap.set r.bank_Vector_BitVec_64_4 k v } := rfl
@[simp] theorem ref_Vector_BitVec_64_4_get_set_same (k : Bank_Vector_BitVec_64_4) (v : (Vector (BitVec 64) 4)) (r : Regs) :
    (ref_Vector_BitVec_64_4 k).get ((ref_Vector_BitVec_64_4 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Vector_BitVec_64_4_get_set_ne {k k' : Bank_Vector_BitVec_64_4} (v : (Vector (BitVec 64) 4)) (r : Regs) (h : k' ≠ k) :
    (ref_Vector_BitVec_64_4 k').get ((ref_Vector_BitVec_64_4 k).set v r) = (ref_Vector_BitVec_64_4 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Vector_BitVec_32_31`. -/
def ref_Vector_BitVec_32_31 (k : Bank_Vector_BitVec_32_31) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 32) 31) where
  get r := r.bank_Vector_BitVec_32_31 k
  set v r := { r with bank_Vector_BitVec_32_31 := RegMap.set r.bank_Vector_BitVec_32_31 k v }
@[simp] theorem ref_Vector_BitVec_32_31_get (k : Bank_Vector_BitVec_32_31) (r : Regs) : (ref_Vector_BitVec_32_31 k).get r = r.bank_Vector_BitVec_32_31 k := rfl
@[simp] theorem ref_Vector_BitVec_32_31_set (k : Bank_Vector_BitVec_32_31) (v : (Vector (BitVec 32) 31)) (r : Regs) :
    (ref_Vector_BitVec_32_31 k).set v r = { r with bank_Vector_BitVec_32_31 := RegMap.set r.bank_Vector_BitVec_32_31 k v } := rfl
@[simp] theorem ref_Vector_BitVec_32_31_get_set_same (k : Bank_Vector_BitVec_32_31) (v : (Vector (BitVec 32) 31)) (r : Regs) :
    (ref_Vector_BitVec_32_31 k).get ((ref_Vector_BitVec_32_31 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Vector_BitVec_32_31_get_set_ne {k k' : Bank_Vector_BitVec_32_31} (v : (Vector (BitVec 32) 31)) (r : Regs) (h : k' ≠ k) :
    (ref_Vector_BitVec_32_31 k').get ((ref_Vector_BitVec_32_31 k).set v r) = (ref_Vector_BitVec_32_31 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Bool`. -/
def ref_Bool (k : Bank_Bool) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs Bool where
  get r := r.bank_Bool k
  set v r := { r with bank_Bool := RegMap.set r.bank_Bool k v }
@[simp] theorem ref_Bool_get (k : Bank_Bool) (r : Regs) : (ref_Bool k).get r = r.bank_Bool k := rfl
@[simp] theorem ref_Bool_set (k : Bank_Bool) (v : Bool) (r : Regs) :
    (ref_Bool k).set v r = { r with bank_Bool := RegMap.set r.bank_Bool k v } := rfl
@[simp] theorem ref_Bool_get_set_same (k : Bank_Bool) (v : Bool) (r : Regs) :
    (ref_Bool k).get ((ref_Bool k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Bool_get_set_ne {k k' : Bank_Bool} (v : Bool) (r : Regs) (h : k' ≠ k) :
    (ref_Bool k').get ((ref_Bool k).set v r) = (ref_Bool k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Int`. -/
def ref_Int (k : Bank_Int) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs Int where
  get r := r.bank_Int k
  set v r := { r with bank_Int := RegMap.set r.bank_Int k v }
@[simp] theorem ref_Int_get (k : Bank_Int) (r : Regs) : (ref_Int k).get r = r.bank_Int k := rfl
@[simp] theorem ref_Int_set (k : Bank_Int) (v : Int) (r : Regs) :
    (ref_Int k).set v r = { r with bank_Int := RegMap.set r.bank_Int k v } := rfl
@[simp] theorem ref_Int_get_set_same (k : Bank_Int) (v : Int) (r : Regs) :
    (ref_Int k).get ((ref_Int k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Int_get_set_ne {k k' : Bank_Int} (v : Int) (r : Regs) (h : k' ≠ k) :
    (ref_Int k').get ((ref_Int k).set v r) = (ref_Int k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `BitVec_1`. -/
def ref_BitVec_1 (k : Bank_BitVec_1) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 1) where
  get r := r.bank_BitVec_1 k
  set v r := { r with bank_BitVec_1 := RegMap.set r.bank_BitVec_1 k v }
@[simp] theorem ref_BitVec_1_get (k : Bank_BitVec_1) (r : Regs) : (ref_BitVec_1 k).get r = r.bank_BitVec_1 k := rfl
@[simp] theorem ref_BitVec_1_set (k : Bank_BitVec_1) (v : (BitVec 1)) (r : Regs) :
    (ref_BitVec_1 k).set v r = { r with bank_BitVec_1 := RegMap.set r.bank_BitVec_1 k v } := rfl
@[simp] theorem ref_BitVec_1_get_set_same (k : Bank_BitVec_1) (v : (BitVec 1)) (r : Regs) :
    (ref_BitVec_1 k).get ((ref_BitVec_1 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_BitVec_1_get_set_ne {k k' : Bank_BitVec_1} (v : (BitVec 1)) (r : Regs) (h : k' ≠ k) :
    (ref_BitVec_1 k').get ((ref_BitVec_1 k).set v r) = (ref_BitVec_1 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `BitVec_56`. -/
def ref_BitVec_56 (k : Bank_BitVec_56) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 56) where
  get r := r.bank_BitVec_56 k
  set v r := { r with bank_BitVec_56 := RegMap.set r.bank_BitVec_56 k v }
@[simp] theorem ref_BitVec_56_get (k : Bank_BitVec_56) (r : Regs) : (ref_BitVec_56 k).get r = r.bank_BitVec_56 k := rfl
@[simp] theorem ref_BitVec_56_set (k : Bank_BitVec_56) (v : (BitVec 56)) (r : Regs) :
    (ref_BitVec_56 k).set v r = { r with bank_BitVec_56 := RegMap.set r.bank_BitVec_56 k v } := rfl
@[simp] theorem ref_BitVec_56_get_set_same (k : Bank_BitVec_56) (v : (BitVec 56)) (r : Regs) :
    (ref_BitVec_56 k).get ((ref_BitVec_56 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_BitVec_56_get_set_ne {k k' : Bank_BitVec_56} (v : (BitVec 56)) (r : Regs) (h : k' ≠ k) :
    (ref_BitVec_56 k').get ((ref_BitVec_56 k).set v r) = (ref_BitVec_56 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `BitVec_16`. -/
def ref_BitVec_16 (k : Bank_BitVec_16) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 16) where
  get r := r.bank_BitVec_16 k
  set v r := { r with bank_BitVec_16 := RegMap.set r.bank_BitVec_16 k v }
@[simp] theorem ref_BitVec_16_get (k : Bank_BitVec_16) (r : Regs) : (ref_BitVec_16 k).get r = r.bank_BitVec_16 k := rfl
@[simp] theorem ref_BitVec_16_set (k : Bank_BitVec_16) (v : (BitVec 16)) (r : Regs) :
    (ref_BitVec_16 k).set v r = { r with bank_BitVec_16 := RegMap.set r.bank_BitVec_16 k v } := rfl
@[simp] theorem ref_BitVec_16_get_set_same (k : Bank_BitVec_16) (v : (BitVec 16)) (r : Regs) :
    (ref_BitVec_16 k).get ((ref_BitVec_16 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_BitVec_16_get_set_ne {k k' : Bank_BitVec_16} (v : (BitVec 16)) (r : Regs) (h : k' ≠ k) :
    (ref_BitVec_16 k').get ((ref_BitVec_16 k).set v r) = (ref_BitVec_16 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `BitVec_4`. -/
def ref_BitVec_4 (k : Bank_BitVec_4) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 4) where
  get r := r.bank_BitVec_4 k
  set v r := { r with bank_BitVec_4 := RegMap.set r.bank_BitVec_4 k v }
@[simp] theorem ref_BitVec_4_get (k : Bank_BitVec_4) (r : Regs) : (ref_BitVec_4 k).get r = r.bank_BitVec_4 k := rfl
@[simp] theorem ref_BitVec_4_set (k : Bank_BitVec_4) (v : (BitVec 4)) (r : Regs) :
    (ref_BitVec_4 k).set v r = { r with bank_BitVec_4 := RegMap.set r.bank_BitVec_4 k v } := rfl
@[simp] theorem ref_BitVec_4_get_set_same (k : Bank_BitVec_4) (v : (BitVec 4)) (r : Regs) :
    (ref_BitVec_4 k).get ((ref_BitVec_4 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_BitVec_4_get_set_ne {k k' : Bank_BitVec_4} (v : (BitVec 4)) (r : Regs) (h : k' ≠ k) :
    (ref_BitVec_4 k').get ((ref_BitVec_4 k).set v r) = (ref_BitVec_4 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `BitVec_128`. -/
def ref_BitVec_128 (k : Bank_BitVec_128) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 128) where
  get r := r.bank_BitVec_128 k
  set v r := { r with bank_BitVec_128 := RegMap.set r.bank_BitVec_128 k v }
@[simp] theorem ref_BitVec_128_get (k : Bank_BitVec_128) (r : Regs) : (ref_BitVec_128 k).get r = r.bank_BitVec_128 k := rfl
@[simp] theorem ref_BitVec_128_set (k : Bank_BitVec_128) (v : (BitVec 128)) (r : Regs) :
    (ref_BitVec_128 k).set v r = { r with bank_BitVec_128 := RegMap.set r.bank_BitVec_128 k v } := rfl
@[simp] theorem ref_BitVec_128_get_set_same (k : Bank_BitVec_128) (v : (BitVec 128)) (r : Regs) :
    (ref_BitVec_128 k).get ((ref_BitVec_128 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_BitVec_128_get_set_ne {k k' : Bank_BitVec_128} (v : (BitVec 128)) (r : Regs) (h : k' ≠ k) :
    (ref_BitVec_128 k').get ((ref_BitVec_128 k).set v r) = (ref_BitVec_128 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Vector_Bool_32`. -/
def ref_Vector_Bool_32 (k : Bank_Vector_Bool_32) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector Bool 32) where
  get r := r.bank_Vector_Bool_32 k
  set v r := { r with bank_Vector_Bool_32 := RegMap.set r.bank_Vector_Bool_32 k v }
@[simp] theorem ref_Vector_Bool_32_get (k : Bank_Vector_Bool_32) (r : Regs) : (ref_Vector_Bool_32 k).get r = r.bank_Vector_Bool_32 k := rfl
@[simp] theorem ref_Vector_Bool_32_set (k : Bank_Vector_Bool_32) (v : (Vector Bool 32)) (r : Regs) :
    (ref_Vector_Bool_32 k).set v r = { r with bank_Vector_Bool_32 := RegMap.set r.bank_Vector_Bool_32 k v } := rfl
@[simp] theorem ref_Vector_Bool_32_get_set_same (k : Bank_Vector_Bool_32) (v : (Vector Bool 32)) (r : Regs) :
    (ref_Vector_Bool_32 k).get ((ref_Vector_Bool_32 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Vector_Bool_32_get_set_ne {k k' : Bank_Vector_Bool_32} (v : (Vector Bool 32)) (r : Regs) (h : k' ≠ k) :
    (ref_Vector_Bool_32 k').get ((ref_Vector_Bool_32 k).set v r) = (ref_Vector_Bool_32 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Vector_BitVec_64_64`. -/
def ref_Vector_BitVec_64_64 (k : Bank_Vector_BitVec_64_64) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 64) where
  get r := r.bank_Vector_BitVec_64_64 k
  set v r := { r with bank_Vector_BitVec_64_64 := RegMap.set r.bank_Vector_BitVec_64_64 k v }
@[simp] theorem ref_Vector_BitVec_64_64_get (k : Bank_Vector_BitVec_64_64) (r : Regs) : (ref_Vector_BitVec_64_64 k).get r = r.bank_Vector_BitVec_64_64 k := rfl
@[simp] theorem ref_Vector_BitVec_64_64_set (k : Bank_Vector_BitVec_64_64) (v : (Vector (BitVec 64) 64)) (r : Regs) :
    (ref_Vector_BitVec_64_64 k).set v r = { r with bank_Vector_BitVec_64_64 := RegMap.set r.bank_Vector_BitVec_64_64 k v } := rfl
@[simp] theorem ref_Vector_BitVec_64_64_get_set_same (k : Bank_Vector_BitVec_64_64) (v : (Vector (BitVec 64) 64)) (r : Regs) :
    (ref_Vector_BitVec_64_64 k).get ((ref_Vector_BitVec_64_64 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Vector_BitVec_64_64_get_set_ne {k k' : Bank_Vector_BitVec_64_64} (v : (Vector (BitVec 64) 64)) (r : Regs) (h : k' ≠ k) :
    (ref_Vector_BitVec_64_64 k').get ((ref_Vector_BitVec_64_64 k).set v r) = (ref_Vector_BitVec_64_64 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Option_InterruptID`. -/
def ref_Option_InterruptID (k : Bank_Option_InterruptID) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Option InterruptID) where
  get r := r.bank_Option_InterruptID k
  set v r := { r with bank_Option_InterruptID := RegMap.set r.bank_Option_InterruptID k v }
@[simp] theorem ref_Option_InterruptID_get (k : Bank_Option_InterruptID) (r : Regs) : (ref_Option_InterruptID k).get r = r.bank_Option_InterruptID k := rfl
@[simp] theorem ref_Option_InterruptID_set (k : Bank_Option_InterruptID) (v : (Option InterruptID)) (r : Regs) :
    (ref_Option_InterruptID k).set v r = { r with bank_Option_InterruptID := RegMap.set r.bank_Option_InterruptID k v } := rfl
@[simp] theorem ref_Option_InterruptID_get_set_same (k : Bank_Option_InterruptID) (v : (Option InterruptID)) (r : Regs) :
    (ref_Option_InterruptID k).get ((ref_Option_InterruptID k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Option_InterruptID_get_set_ne {k k' : Bank_Option_InterruptID} (v : (Option InterruptID)) (r : Regs) (h : k' ≠ k) :
    (ref_Option_InterruptID k').get ((ref_Option_InterruptID k).set v r) = (ref_Option_InterruptID k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `BitVec_8`. -/
def ref_BitVec_8 (k : Bank_BitVec_8) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 8) where
  get r := r.bank_BitVec_8 k
  set v r := { r with bank_BitVec_8 := RegMap.set r.bank_BitVec_8 k v }
@[simp] theorem ref_BitVec_8_get (k : Bank_BitVec_8) (r : Regs) : (ref_BitVec_8 k).get r = r.bank_BitVec_8 k := rfl
@[simp] theorem ref_BitVec_8_set (k : Bank_BitVec_8) (v : (BitVec 8)) (r : Regs) :
    (ref_BitVec_8 k).set v r = { r with bank_BitVec_8 := RegMap.set r.bank_BitVec_8 k v } := rfl
@[simp] theorem ref_BitVec_8_get_set_same (k : Bank_BitVec_8) (v : (BitVec 8)) (r : Regs) :
    (ref_BitVec_8 k).get ((ref_BitVec_8 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_BitVec_8_get_set_ne {k k' : Bank_BitVec_8} (v : (BitVec 8)) (r : Regs) (h : k' ≠ k) :
    (ref_BitVec_8 k').get ((ref_BitVec_8 k).set v r) = (ref_BitVec_8 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `BitVec_2`. -/
def ref_BitVec_2 (k : Bank_BitVec_2) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 2) where
  get r := r.bank_BitVec_2 k
  set v r := { r with bank_BitVec_2 := RegMap.set r.bank_BitVec_2 k v }
@[simp] theorem ref_BitVec_2_get (k : Bank_BitVec_2) (r : Regs) : (ref_BitVec_2 k).get r = r.bank_BitVec_2 k := rfl
@[simp] theorem ref_BitVec_2_set (k : Bank_BitVec_2) (v : (BitVec 2)) (r : Regs) :
    (ref_BitVec_2 k).set v r = { r with bank_BitVec_2 := RegMap.set r.bank_BitVec_2 k v } := rfl
@[simp] theorem ref_BitVec_2_get_set_same (k : Bank_BitVec_2) (v : (BitVec 2)) (r : Regs) :
    (ref_BitVec_2 k).get ((ref_BitVec_2 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_BitVec_2_get_set_ne {k k' : Bank_BitVec_2} (v : (BitVec 2)) (r : Regs) (h : k' ≠ k) :
    (ref_BitVec_2 k').get ((ref_BitVec_2 k).set v r) = (ref_BitVec_2 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Vector_BitVec_64_7`. -/
def ref_Vector_BitVec_64_7 (k : Bank_Vector_BitVec_64_7) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (Vector (BitVec 64) 7) where
  get r := r.bank_Vector_BitVec_64_7 k
  set v r := { r with bank_Vector_BitVec_64_7 := RegMap.set r.bank_Vector_BitVec_64_7 k v }
@[simp] theorem ref_Vector_BitVec_64_7_get (k : Bank_Vector_BitVec_64_7) (r : Regs) : (ref_Vector_BitVec_64_7 k).get r = r.bank_Vector_BitVec_64_7 k := rfl
@[simp] theorem ref_Vector_BitVec_64_7_set (k : Bank_Vector_BitVec_64_7) (v : (Vector (BitVec 64) 7)) (r : Regs) :
    (ref_Vector_BitVec_64_7 k).set v r = { r with bank_Vector_BitVec_64_7 := RegMap.set r.bank_Vector_BitVec_64_7 k v } := rfl
@[simp] theorem ref_Vector_BitVec_64_7_get_set_same (k : Bank_Vector_BitVec_64_7) (v : (Vector (BitVec 64) 7)) (r : Regs) :
    (ref_Vector_BitVec_64_7 k).get ((ref_Vector_BitVec_64_7 k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Vector_BitVec_64_7_get_set_ne {k k' : Bank_Vector_BitVec_64_7} (v : (Vector (BitVec 64) 7)) (r : Regs) (h : k' ≠ k) :
    (ref_Vector_BitVec_64_7 k').get ((ref_Vector_BitVec_64_7 k).set v r) = (ref_Vector_BitVec_64_7 k').get r := RegMap.set_ne _ _ h

/-- Typed reference to register `k` of bank `Signal`. -/
def ref_Signal (k : Bank_Signal) : Sail.ConcurrencyInterfaceV1.RegisterRef Regs Signal where
  get r := r.bank_Signal k
  set v r := { r with bank_Signal := RegMap.set r.bank_Signal k v }
@[simp] theorem ref_Signal_get (k : Bank_Signal) (r : Regs) : (ref_Signal k).get r = r.bank_Signal k := rfl
@[simp] theorem ref_Signal_set (k : Bank_Signal) (v : Signal) (r : Regs) :
    (ref_Signal k).set v r = { r with bank_Signal := RegMap.set r.bank_Signal k v } := rfl
@[simp] theorem ref_Signal_get_set_same (k : Bank_Signal) (v : Signal) (r : Regs) :
    (ref_Signal k).get ((ref_Signal k).set v r) = v := RegMap.set_same _ _ _
@[simp] theorem ref_Signal_get_set_ne {k k' : Bank_Signal} (v : Signal) (r : Regs) (h : k' ≠ k) :
    (ref_Signal k').get ((ref_Signal k).set v r) = (ref_Signal k').get r := RegMap.set_ne _ _ h

end Regs
