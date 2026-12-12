/******************************************************************************/
/*  BSD 3-clause Clear License                                                */
/*                                                                            */
/*  Copyright (c) 2023                                                        */
/*    Arm Limited (or its affiliates),                                        */
/*    Thomas Bauereiss,                                                       */
/*    Brian Campbell,                                                         */
/*    Alasdair Armstrong,                                                     */
/*    Alastair Reid,                                                          */
/*    Peter Sewell                                                            */
/*                                                                            */
/*  All rights reserved.                                                      */
/*                                                                            */
/*  Redistribution and use in source and binary forms, with or without        */
/*  modification, are permitted (subject to the limitations in the            */
/*  disclaimer below) provided that the following conditions are met:         */
/*                                                                            */
/*    * Redistributions of source code must retain the above copyright        */
/*      notice, this list of conditions and the following disclaimer.         */
/*    * Redistributions in binary form must reproduce the above copyright     */
/*      notice, this list of conditions and the following disclaimer in the   */
/*      documentation and/or other materials provided with the distribution.  */
/*    * Neither the name of ARM Limited nor the names of its contributors     */
/*      may be used to endorse or promote products derived from this          */
/*      software without specific prior written permission.                   */
/*                                                                            */
/*  NO EXPRESS OR IMPLIED LICENSES TO ANY PARTY'S PATENT RIGHTS ARE GRANTED   */
/*  BY THIS LICENSE. THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND   */
/*  CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING,    */
/*  BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND         */
/*  FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.  IN NO EVENT SHALL THE   */
/*  COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT,      */
/*  INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT  */
/*  NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF      */
/*  USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON    */
/*  ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT   */
/*  (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF  */
/*  THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.         */
/******************************************************************************/


// C27b numeric-domain repairs, applied after armcert-c27.sail.
// Full source typecheck and focused producer tests pass; final integration receipt is separate.
// Debug ranges: Arm ARM D2.9.1 (2..64, capped16 before Debugv8p9 or with AArch32 EL1).
// https://support.arm.com/documentation/ddi0487/mb/-Part-D-The-AArch64-System-Level-Architecture/-Chapter-D2-AArch64-Self-hosted-Debug/-D2-9-Watchpoint-exceptions/-D2-9-1-About-Watchpoint-exceptions
// Other domains: exact existing sail-arm7d05816 consuming predicates, copied below.
// https://support.arm.com/documentation/ddi0597/2020-12/Shared-Pseudocode/Shared-Debug?lang=en
// Rank selection preserves every legal encoding; no oracle premise or fixed profile.


val C27bDebugCount : forall ('extended : Bool). bool('extended) -> int
function C27bDebugCount extended = {
    let 'limit = if extended then 64 else 16;
    return(undefined : range(2, 'limit))
}

val C27bContextCount : forall 'b. int('b) -> int
function C27bContextCount b = {
    assert(b >= 1);
    return(undefined : range(1, 'b))
}

val C27bSelect : bits(256) -> int
function C27bSelect allowed = {
    count : int = 0;
    foreach (i from 0 to 255) {
        if allowed[i] == bitone then { count = count + 1 }
    };
    let 'count = count;
    assert(count >= 1);
    rank : int = (undefined : range(0, 'count - 1));
    foreach (i from 0 to 255) {
        if allowed[i] == bitone then {
            if rank == 0 then { return(i) };
            rank = rank - 1
        }
    };
    Unreachable();
    return(0)
}

val C27bReservedBP64 : (bits(1), bits(4), bool) -> bool
function C27bReservedBP64 (bt2_in, bt_in, context_aware) = {
    bt2 : bits(1) = bt2_in;
    bt : bits(4) = bt_in;
    reserved : bool = false;
    if bt2 == 0b0 then {
        if not_bool((match bt {
          [bitzero, _, bitzero, _] => true,
          _ => false
        }) : bool) & not_bool(context_aware) then {
            reserved = true
        };
        if (match bt {
          [bitone, _, _, _] => true,
          _ => false
        }) : bool & not_bool(HaveEL(EL2)) then {
            reserved = true
        };
        if ((match bt {
          [bitzero, bitone, bitone, _] => true,
          [bitone, bitone, _, _] => true,
          _ => false
        }) : bool & not_bool(HaveVirtHostExt())) & not_bool(HaveV82Debug()) then {
            reserved = true
        };
        if ((match bt {
          [bitzero, bitone, bitzero, _] => true,
          _ => false
        }) : bool & not_bool(HaveFeatABLE())) & not_bool(HaveAArch32EL(EL1)) then {
            reserved = true
        };
        ()
    } else {
        if not_bool((match bt {
          [bitzero, _, bitzero, _] => true,
          _ => false
        }) : bool) then {
            reserved = true
        };
        ()
    };
    return(reserved)
}

val C27bReservedBP32 : (bits(4), bool) -> bool
function C27bReservedBP32 (bt_in, context_aware) = {
    bt : bits(4) = bt_in;
    reserved : bool = false;
    if (match bt {
      [bitzero, bitone, bitzero, _] => true,
      _ => false
    }) : bool & HaltOnBreakpointOrWatchpoint() then {
        reserved = true
    };
    if not_bool((match bt {
      [bitzero, _, bitzero, _] => true,
      _ => false
    }) : bool) & not_bool(context_aware) then {
        reserved = true
    };
    if (match bt {
      [bitone, _, _, _] => true,
      _ => false
    }) : bool & not_bool(HaveEL(EL2)) then {
        reserved = true
    };
    if ((match bt {
      [bitzero, bitone, bitone, _] => true,
      [bitone, bitone, _, _] => true,
      _ => false
    }) : bool & not_bool(HaveVirtHostExt())) & not_bool(HaveV82Debug()) then {
        reserved = true
    };
    return(reserved)
}

val C27bReservedControl : (bits(2), bits(1), bits(1), bits(2), bool) -> bool
function C27bReservedControl (ssc_in, ssce_in, hmc_in, pxc_in, isbreakpnt) = {
    if not_bool(HaveRME()) then {
        if ssce_in != 0b0 then { return(true) }
    };
    reserved : bool = false;
    ssc : bits(2) = ssc_in;
    ssce : bits(1) = ssce_in;
    hmc : bits(1) = hmc_in;
    pxc : bits(2) = pxc_in;
    match ((hmc @ ssce) @ ssc) @ pxc {
      0b001110 => {
          reserved = true
      },
      [bitzero, bitzero, bitone, _, _, _] => {
          reserved = not_bool(HaveSecureState())
      },
      [bitone, bitzero, bitzero, bitzero, _, bitzero] => {
          reserved = true
      },
      0b100110 => {
          reserved = true
      },
      [bitone, bitzero, bitone, _, bitone, bitzero] => {
          reserved = true
      },
      [_, bitone, _, _, _, _] => {
          reserved = ssc != 0b01 | (hmc @ pxc) == 0b000 | (hmc @ pxc) == 0b110
      },
      _ => {
          reserved = false
      }
    };
    if ((not_bool(isbreakpnt) | not_bool(HaveAArch32EL(EL1))) & (hmc @ pxc) == 0b000) & ssc != 0b11 then {
        reserved = true
    };
    if (not_bool(HaveEL(EL3)) & not_bool(HaveEL(EL2))) & (hmc != 0b0 | ssc != 0b00) then {
        reserved = true
    };
    if (not_bool(HaveEL(EL3)) & (ssc == 0b01 | ssc == 0b10)) & ((hmc @ ssc) @ pxc) != 0b10100 then {
        reserved = true
    };
    if (not_bool(HaveEL(EL3)) | not_bool(HaveAArch64())) & ((hmc @ ssc) @ pxc) == 0b11000 then {
        reserved = true
    };
    if not_bool(HaveEL(EL2)) & ((hmc @ ssc) @ pxc) == 0b11100 then {
        reserved = true
    };
    if not_bool(HaveSecureEL2Ext()) & (match (hmc @ ssc) @ pxc {
      0b01100 => true,
      0b10100 => true,
      [_, bitone, bitone, _, bitone] => true,
      _ => false
    }) : bool then {
        reserved = true
    };
    return(reserved)
}

val C27bConstrainBP : (bool, bool) -> (Constraint, bits(5))
function C27bConstrainBP (aarch64, context_aware) = {
    let disabled : bool = undefined;
    if disabled then { return((Constraint_DISABLED, undefined : bits(5))) };
    allowed : bits(256) = Zeros(256);
    foreach (i from 0 to 31) {
        let raw : bits(5) = i[4 .. 0];
        let valid : bool = if aarch64 then not_bool(C27bReservedBP64([raw[4]], raw[3 .. 0], context_aware))
                          else i < 16 & not_bool(C27bReservedBP32(raw[3 .. 0], context_aware));
        if valid then { allowed[i] = bitone }
    };
    let selected : int = C27bSelect(allowed);
    return((Constraint_UNKNOWN, selected[4 .. 0]))
}

val C27bConstrainControl : bool -> (Constraint, bits(6))
function C27bConstrainControl isbreakpnt = {
    let disabled : bool = undefined;
    if disabled then { return((Constraint_DISABLED, undefined : bits(6))) };
    allowed : bits(256) = Zeros(256);
    foreach (i from 0 to 63) {
        let raw : bits(6) = i[5 .. 0];
        if not_bool(C27bReservedControl(raw[4 .. 3], [raw[2]], [raw[5]], raw[1 .. 0], isbreakpnt)) then {
            allowed[i] = bitone
        }
    };
    let selected : int = C27bSelect(allowed);
    return((Constraint_UNKNOWN, selected[5 .. 0]))
}

val C27bMAIR : bool -> bits(8)
function C27bMAIR s1aarch64 = {
    allowed : bits(256) = Zeros(256);
    foreach (i from 0 to 255) {
        if not_bool(S1ConstrainUnpredictableRESMAIR(i[7 .. 0], s1aarch64)) then { allowed[i] = bitone }
    };
    let selected : int = C27bSelect(allowed);
    return(selected[7 .. 0])
}

val C27bSimpleAllowed : (Unpredictable, int) -> bool
function C27bSimpleAllowed (which, i) = {
    if which == Unpredictable_EL2TIMESTAMP then { return(i != 2 | HaveECVExt()) };
    if which == Unpredictable_EL1TIMESTAMP then { return(i != 0 & (i != 2 | HaveECVExt())) };
    if which == Unpredictable_RESERVEDNSxB then { return(i != 4 & i != 5 & (HaveSecureEL2Ext() | i >= 2)) };
    if which == Unpredictable_RESTCF then { return(i != 3 | HaveMTEAsymFaultExt()) };
    if which == Unpredictable_PMSCR_PCT then { return(i != 2 & (i != 3 | HaveECVExt())) };
    if which == Unpredictable_RESDACR then { return(i != 2) };
    if which == Unpredictable_RESTEXCB then { return(i != 5 & (i < 9 | i >= 16)) };
    if which == Unpredictable_RESPRRR then { return(i != 3) };
    return(true)
}

// C27b: getNumBreakpoints
val getNumBreakpoints : unit -> int

function getNumBreakpoints () = {
    return(C27bDebugCount(Havev8p9Debug() & not_bool(HaveAArch32EL(EL1))))
}

// C27b: getNumWatchpoints
val getNumWatchpoints : unit -> int

function getNumWatchpoints () = {
    return(C27bDebugCount(Havev8p9Debug() & not_bool(HaveAArch32EL(EL1))))
}

// C27b: getNumCtxBreakpoints
val getNumCtxBreakpoints : unit -> int

function getNumCtxBreakpoints () = {
    return(C27bContextCount(getNumBreakpoints()))
}

// C27b: NumContextAwareBreakpointsImplemented
val NumContextAwareBreakpointsImplemented : forall 'b. int('b) -> int

function NumContextAwareBreakpointsImplemented b = {
    return(C27bContextCount(b))
}

// C27b: ContextMatchingBreakpointRange
val ContextMatchingBreakpointRange : unit -> (int, int)

function ContextMatchingBreakpointRange () = {
    let 'b = NumBreakpointsImplemented();
    let 'c = NumContextAwareBreakpointsImplemented(b);
    if b <= 16 then {
        return((b - c, b - 1))
    } else if c <= 16 then {
        return((16 - c, 15))
    } else {
        return((0, c - 1))
    }
}

// C27b: AArch64_ReservedBreakpointType
val AArch64_ReservedBreakpointType : forall 'n.
  (int('n), bits(1), bits(4)) -> (Constraint, bits(1), bits(4))

function AArch64_ReservedBreakpointType (n, bt2_in, bt_in) = {
    bt2 : bits(1) = bt2_in;
    bt : bits(4) = bt_in;
    reserved : bool = false;
    let 'b = NumBreakpointsImplemented();
    let context_aware : bool = n >= b - NumContextAwareBreakpointsImplemented(b);
    if bt2 == 0b0 then {
        if not_bool((match bt {
          [bitzero, _, bitzero, _] => true,
          _ => false
        }) : bool) & not_bool(context_aware) then {
            reserved = true
        };
        if (match bt {
          [bitone, _, _, _] => true,
          _ => false
        }) : bool & not_bool(HaveEL(EL2)) then {
            reserved = true
        };
        if ((match bt {
          [bitzero, bitone, bitone, _] => true,
          [bitone, bitone, _, _] => true,
          _ => false
        }) : bool & not_bool(HaveVirtHostExt())) & not_bool(HaveV82Debug()) then {
            reserved = true
        };
        if ((match bt {
          [bitzero, bitone, bitzero, _] => true,
          _ => false
        }) : bool & not_bool(HaveFeatABLE())) & not_bool(HaveAArch32EL(EL1)) then {
            reserved = true
        };
        ()
    } else {
        if not_bool((match bt {
          [bitzero, _, bitzero, _] => true,
          _ => false
        }) : bool) then {
            reserved = true
        };
        ()
    };
    if reserved then {
        c : Constraint = undefined;
        (c, (bt2 @ bt)) = C27bConstrainBP(true, context_aware);
        assert(c == Constraint_DISABLED | c == Constraint_UNKNOWN);
        if c == Constraint_DISABLED then {
            return((c, __UNKNOWN_bit(), __UNKNOWN_bits(4)))
        };
        ()
    };
    return((Constraint_NONE, bt2, bt))
}

// C27b: AArch32_ReservedBreakpointType
val AArch32_ReservedBreakpointType : forall 'n.
  (int('n), bits(4)) -> (Constraint, bits(4))

function AArch32_ReservedBreakpointType (n, bt_in) = {
    bt : bits(4) = bt_in;
    reserved : bool = false;
    let 'b = NumBreakpointsImplemented();
    let context_aware : bool = n >= b - NumContextAwareBreakpointsImplemented(b);
    if (match bt {
      [bitzero, bitone, bitzero, _] => true,
      _ => false
    }) : bool & HaltOnBreakpointOrWatchpoint() then {
        reserved = true
    };
    if not_bool((match bt {
      [bitzero, _, bitzero, _] => true,
      _ => false
    }) : bool) & not_bool(context_aware) then {
        reserved = true
    };
    if (match bt {
      [bitone, _, _, _] => true,
      _ => false
    }) : bool & not_bool(HaveEL(EL2)) then {
        reserved = true
    };
    if ((match bt {
      [bitzero, bitone, bitone, _] => true,
      [bitone, bitone, _, _] => true,
      _ => false
    }) : bool & not_bool(HaveVirtHostExt())) & not_bool(HaveV82Debug()) then {
        reserved = true
    };
    if reserved then {
        c : Constraint = undefined;
        let (choice, raw : bits(5)) = C27bConstrainBP(false, context_aware);
        c = choice;
        bt = raw[3 .. 0];
        assert(c == Constraint_DISABLED | c == Constraint_UNKNOWN);
        if c == Constraint_DISABLED then {
            return((c, __UNKNOWN_bits(4)))
        };
        ()
    };
    return((Constraint_NONE, bt))
}

// C27b: ConstrainUnpredictableInteger
val ConstrainUnpredictableInteger : forall 'high 'low.
  (int('low), int('high), Unpredictable) -> (Constraint, int)

function ConstrainUnpredictableInteger (low, high, which) = {
    assert(low <= high);
    c : Constraint = undefined;
    if which == Unpredictable_BPNOTIMPL then {
        c = if (undefined : bool) then Constraint_DISABLED else Constraint_UNKNOWN
    } else if which == Unpredictable_BPNOTCTXCMP | which == Unpredictable_RESBPMASK | which == Unpredictable_RESWPMASK then {
        let tag : range(0, 2) = undefined;
        c = if tag == 0 then Constraint_DISABLED else if tag == 1 then Constraint_NONE else Constraint_UNKNOWN
    };
    let value_name : range('low, 'high) = undefined;
    return((c, value_name))
}

// C27b: CheckValidStateMatch
val CheckValidStateMatch : forall ('isbreakpnt : Bool).
  (bits(2), bits(1), bits(1), bits(2), bool('isbreakpnt)) -> (Constraint, bits(2), bits(1), bits(1), bits(2))

function CheckValidStateMatch (ssc_in, ssce_in, hmc_in, pxc_in, isbreakpnt) = {
    if not_bool(HaveRME()) then {
        assert(ssce_in == 0b0)
    };
    reserved : bool = false;
    ssc : bits(2) = ssc_in;
    ssce : bits(1) = ssce_in;
    hmc : bits(1) = hmc_in;
    pxc : bits(2) = pxc_in;
    match ((hmc @ ssce) @ ssc) @ pxc {
      0b001110 => {
          reserved = true
      },
      [bitzero, bitzero, bitone, _, _, _] => {
          reserved = not_bool(HaveSecureState())
      },
      [bitone, bitzero, bitzero, bitzero, _, bitzero] => {
          reserved = true
      },
      0b100110 => {
          reserved = true
      },
      [bitone, bitzero, bitone, _, bitone, bitzero] => {
          reserved = true
      },
      [_, bitone, _, _, _, _] => {
          reserved = ssc != 0b01 | (hmc @ pxc) == 0b000 | (hmc @ pxc) == 0b110
      },
      _ => {
          reserved = false
      }
    };
    if ((not_bool(isbreakpnt) | not_bool(HaveAArch32EL(EL1))) & (hmc @ pxc) == 0b000) & ssc != 0b11 then {
        reserved = true
    };
    if (not_bool(HaveEL(EL3)) & not_bool(HaveEL(EL2))) & (hmc != 0b0 | ssc != 0b00) then {
        reserved = true
    };
    if (not_bool(HaveEL(EL3)) & (ssc == 0b01 | ssc == 0b10)) & ((hmc @ ssc) @ pxc) != 0b10100 then {
        reserved = true
    };
    if (not_bool(HaveEL(EL3)) | not_bool(HaveAArch64())) & ((hmc @ ssc) @ pxc) == 0b11000 then {
        reserved = true
    };
    if not_bool(HaveEL(EL2)) & ((hmc @ ssc) @ pxc) == 0b11100 then {
        reserved = true
    };
    if not_bool(HaveSecureEL2Ext()) & (match (hmc @ ssc) @ pxc {
      0b01100 => true,
      0b10100 => true,
      [_, bitone, bitone, _, bitone] => true,
      _ => false
    }) : bool then {
        reserved = true
    };
    if reserved then {
        c : Constraint = undefined;
        (c, (hmc @ ssc @ ssce @ pxc)) = C27bConstrainControl(isbreakpnt);
        assert(c == Constraint_DISABLED | c == Constraint_UNKNOWN);
        if c == Constraint_DISABLED then {
            return((c, __UNKNOWN_bits(2), __UNKNOWN_bit(), __UNKNOWN_bit(), __UNKNOWN_bits(2)))
        };
        ()
    };
    return((Constraint_NONE, ssc, ssce, hmc, pxc))
}

// C27b: S1DecodeMemAttrs
val S1DecodeMemAttrs : forall ('s1aarch64 : Bool).
  (bits(8), bits(2), bool('s1aarch64), S1TTWParams) -> MemoryAttributes

function S1DecodeMemAttrs (attr_in, sh, s1aarch64, walkparams) = {
    attr : bits(8) = attr_in;
    if S1ConstrainUnpredictableRESMAIR(attr, s1aarch64) then {
        let __tup_1 : bits(8) = C27bMAIR(s1aarch64);
        attr = __tup_1
    };
    memattrs : MemoryAttributes = undefined;
    match attr {
      [bitzero, bitzero, bitzero, bitzero, _, _, _, _] => {
          memattrs.memtype = MemType_Device;
          memattrs.device = DecodeDevice(attr[3 .. 2]);
          memattrs.xs = if s1aarch64 then not_vec([attr[0]]) else 0b1
      },
      0b01000000 => {
          assert(s1aarch64 & HaveFeatXS());
          memattrs.memtype = MemType_Normal;
          memattrs.outer.attrs = MemAttr_NC;
          memattrs.inner.attrs = MemAttr_NC;
          memattrs.xs = 0b0
      },
      0b10100000 => {
          assert(s1aarch64 & HaveFeatXS());
          memattrs.memtype = MemType_Normal;
          memattrs.outer.attrs = MemAttr_WT;
          memattrs.outer.hints = MemHint_RA;
          memattrs.outer.transient = false;
          memattrs.inner.attrs = MemAttr_WT;
          memattrs.inner.hints = MemHint_RA;
          memattrs.inner.transient = false;
          memattrs.xs = 0b0
      },
      0b11110000 => {
          assert(s1aarch64 & HaveMTE2Ext());
          memattrs.memtype = MemType_Normal;
          memattrs.outer.attrs = MemAttr_WB;
          memattrs.outer.hints = MemHint_RWA;
          memattrs.outer.transient = false;
          memattrs.inner.attrs = MemAttr_WB;
          memattrs.inner.hints = MemHint_RWA;
          memattrs.inner.transient = false;
          memattrs.xs = 0b0
      },
      _ => {
          memattrs.memtype = MemType_Normal;
          memattrs.outer = DecodeLDFAttr(attr[7 .. 4]);
          memattrs.inner = DecodeLDFAttr(attr[3 .. 0]);
          if memattrs.inner.attrs == MemAttr_WB & memattrs.outer.attrs == MemAttr_WB then {
              memattrs.xs = 0b0
          } else {
              memattrs.xs = 0b1
          }
      }
    };
    if s1aarch64 & attr == 0b11110000 then {
        memattrs.tags = MemTag_AllocationTagged
    } else if s1aarch64 & walkparams.mtx == 0b1 then {
        memattrs.tags = MemTag_CanonicallyTagged
    } else {
        memattrs.tags = MemTag_Untagged
    };
    memattrs.notagaccess = false;
    memattrs.shareability = DecodeShareability(sh);
    return(memattrs)
}

// C27b: EffectiveMDSELR_EL1_BANK
val EffectiveMDSELR_EL1_BANK : unit -> bits(2)

function EffectiveMDSELR_EL1_BANK () = {
    let 'num_bp = NumBreakpointsImplemented();
    let 'num_wp = NumWatchpointsImplemented();
    if num_bp <= 16 & num_wp <= 16 then {
        return(0b00)
    };
    if (HaveEL(EL3) & MDCR_EL3[EBWE] == 0b0 | (PSTATE.EL != EL3 & EL2Enabled()) & MDCR_EL2[EBWE] == 0b0) | PSTATE.EL == EL1 & MDSCR_EL1[EMBWE] == 0b0 then {
        return(0b00)
    };
    bank : bits(2) = MDSELR_EL1[BANK];
    if (bank == 0b11 & num_bp <= 48) & num_wp <= 48 | (bank == 0b10 & num_bp <= 32) & num_wp <= 32 then {
        let 'maximum = if num_bp > num_wp then num_bp else num_wp;
        let 'last_bank = DIV(maximum - 1, 16);
        let selected : range(0, 'last_bank) = undefined;
        let __tup_1 : bits(2) = selected[1 .. 0];
        bank = __tup_1
    };
    return(bank)
}

// C27b: AArch32_GetS2TTWParams
val AArch32_GetS2TTWParams : unit -> S2TTWParams

function AArch32_GetS2TTWParams () = {
    walkparams : S2TTWParams = undefined;
    walkparams.tgx = TGx_4KB;
    walkparams.s = VTCR_read()[S];
    walkparams.t0sz = VTCR_read()[T0SZ];
    walkparams.sl0 = VTCR_read()[SL0];
    walkparams.irgn = VTCR_read()[IRGN0];
    walkparams.orgn = VTCR_read()[ORGN0];
    walkparams.sh = VTCR_read()[SH0];
    walkparams.ee = HSCTLR_read()[EE];
    walkparams.ptw = HCR_read()[PTW];
    walkparams.vm = HCR_read()[VM] | HCR_read()[DC];
    if walkparams.s != [walkparams.t0sz[3]] then {
        let low : bits(3) = undefined;
        let __tup_1 : bits(4) = walkparams.s @ low;
        walkparams.t0sz = __tup_1
    };
    return(walkparams)
}

// C27b: ConstrainUnpredictableBits
val ConstrainUnpredictableBits : forall 'width, 'width >= 0.
  (Unpredictable, int('width)) -> (Constraint, bits('width))

function ConstrainUnpredictableBits (which, width) = {
    let bounded : bool = which == Unpredictable_EL2TIMESTAMP | which == Unpredictable_EL1TIMESTAMP |
        which == Unpredictable_RESERVEDNSxB | which == Unpredictable_RESTCF |
        which == Unpredictable_PMSCR_PCT | which == Unpredictable_RESDACR |
        which == Unpredictable_RESTEXCB | which == Unpredictable_RESPRRR;
    if bounded then {
        assert(width <= 8);
        allowed : bits(256) = Zeros(256);
        foreach (i from 0 to 255) {
            if i < pow2(width) & C27bSimpleAllowed(which, i) then { allowed[i] = bitone }
        };
        let selected : int = C27bSelect(allowed);
        let c : Constraint = undefined;
        return((c, get_slice_int(width, selected, 0)))
    };
    return(undefined : (Constraint, bits('width)))
}
