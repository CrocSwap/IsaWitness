// C47 DRAFT: bounded CU tag domains. NOT ACCEPTED: remaining primary-source review recorded in domains.json.
// Arm DDI0596 ID032522 Shared Pseudocode p3957: permitted list is determined by callsite assert/case.
// Rank order below is the semantic transport contract; numerical old/new oracle streams are NOT identical.
// Each invocation evaluates its bounded rank afresh; no configuration register or cached result.

val C47PickALUEXCEPTIONRETURN : unit -> Constraint
function C47PickALUEXCEPTIONRETURN () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_NOP else Constraint_UNDEF)
}

val C47PickBASEOVERLAP : unit -> Constraint
function C47PickBASEOVERLAP () = {
    let rank : range(0, 2) = undefined;
    return(if rank == 0 then Constraint_NOP else if rank == 1 then Constraint_UNDEF else Constraint_UNKNOWN)
}

val C47PickBPNOTCTXCMP : unit -> Constraint
function C47PickBPNOTCTXCMP () = {
    let rank : range(0, 2) = undefined;
    return(if rank == 0 then Constraint_DISABLED else if rank == 1 then Constraint_NONE else Constraint_UNKNOWN)
}

val C47PickBPNOTIMPL : unit -> Constraint
function C47PickBPNOTIMPL () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_DISABLED else Constraint_UNKNOWN)
}

val C47PickDATAOVERLAP : unit -> Constraint
function C47PickDATAOVERLAP () = {
    let rank : range(0, 2) = undefined;
    return(if rank == 0 then Constraint_NOP else if rank == 1 then Constraint_UNDEF else Constraint_UNKNOWN)
}

val C47PickDEVICETAGSTORE : unit -> Constraint
function C47PickDEVICETAGSTORE () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_FAULT else Constraint_NONE)
}

val C47PickDEVPAGE2 : unit -> Constraint
function C47PickDEVPAGE2 () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_FAULT else Constraint_NONE)
}

val C47PickINSTRDEVICE : unit -> Constraint
function C47PickINSTRDEVICE () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_FAULT else Constraint_NONE)
}

val C47PickLDPOVERLAP : unit -> Constraint
function C47PickLDPOVERLAP () = {
    let rank : range(0, 2) = undefined;
    return(if rank == 0 then Constraint_NOP else if rank == 1 then Constraint_UNDEF else Constraint_UNKNOWN)
}

val C47PickLS64UNSUPPORTED : unit -> Constraint
function C47PickLS64UNSUPPORTED () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_FAULT else Constraint_LIMITED_ATOMICITY)
}

val C47PickMOPSOVERLAP31 : unit -> Constraint
function C47PickMOPSOVERLAP31 () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_NOP else Constraint_UNDEF)
}

val C47PickNVNV1 : unit -> Constraint
function C47PickNVNV1 () = {
    let rank : range(0, 2) = undefined;
    return(if rank == 0 then Constraint_NVNV1_00 else if rank == 1 then Constraint_NVNV1_01 else Constraint_NVNV1_11)
}

val C47PickRESBPMASK : unit -> Constraint
function C47PickRESBPMASK () = {
    let rank : range(0, 2) = undefined;
    return(if rank == 0 then Constraint_DISABLED else if rank == 1 then Constraint_NONE else Constraint_UNKNOWN)
}

val C47PickRESTnSZ : unit -> Constraint
function C47PickRESTnSZ () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_FORCE else Constraint_NONE)
}

val C47PickRESWPMASK : unit -> Constraint
function C47PickRESWPMASK () = {
    let rank : range(0, 2) = undefined;
    return(if rank == 0 then Constraint_DISABLED else if rank == 1 then Constraint_NONE else Constraint_UNKNOWN)
}

val C47PickS2RESMEMATTR : unit -> Constraint
function C47PickS2RESMEMATTR () = {
    let rank : range(0, 2) = undefined;
    return(if rank == 0 then Constraint_NC else if rank == 1 then Constraint_WT else Constraint_WB)
}

val C47PickSMD : unit -> Constraint
function C47PickSMD () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_NOP else Constraint_UNDEF)
}

val C47PickShareability : unit -> Constraint
function C47PickShareability () = {
    let rank : range(0, 2) = undefined;
    return(if rank == 0 then Constraint_OSH else if rank == 1 then Constraint_ISH else Constraint_NSH)
}

val C47PickVMSR : unit -> Constraint
function C47PickVMSR () = {
    let rank : range(0, 1) = undefined;
    return(if rank == 0 then Constraint_NOP else Constraint_UNDEF)
}

val C47PickWBOVERLAPLD : unit -> Constraint
function C47PickWBOVERLAPLD () = {
    let rank : range(0, 3) = undefined;
    return(if rank == 0 then Constraint_NOP else if rank == 1 then Constraint_UNDEF else if rank == 2 then Constraint_UNKNOWN else Constraint_WBSUPPRESS)
}

val C47PickWBOVERLAPST : unit -> Constraint
function C47PickWBOVERLAPST () = {
    let rank : range(0, 3) = undefined;
    return(if rank == 0 then Constraint_NONE else if rank == 1 then Constraint_NOP else if rank == 2 then Constraint_UNDEF else Constraint_UNKNOWN)
}

val ConstrainUnpredictable : Unpredictable -> Constraint
function ConstrainUnpredictable which = {
    match which {
      Unpredictable_ALUEXCEPTIONRETURN => { return(C47PickALUEXCEPTIONRETURN()) },
      Unpredictable_BASEOVERLAP => { return(C47PickBASEOVERLAP()) },
      Unpredictable_BPNOTCTXCMP => { return(C47PickBPNOTCTXCMP()) },
      Unpredictable_BPNOTIMPL => { return(C47PickBPNOTIMPL()) },
      Unpredictable_DATAOVERLAP => { return(C47PickDATAOVERLAP()) },
      Unpredictable_DEVICETAGSTORE => { return(C47PickDEVICETAGSTORE()) },
      Unpredictable_DEVPAGE2 => { return(C47PickDEVPAGE2()) },
      Unpredictable_INSTRDEVICE => { return(C47PickINSTRDEVICE()) },
      Unpredictable_LDPOVERLAP => { return(C47PickLDPOVERLAP()) },
      Unpredictable_LS64UNSUPPORTED => { return(C47PickLS64UNSUPPORTED()) },
      Unpredictable_MOPSOVERLAP31 => { return(C47PickMOPSOVERLAP31()) },
      Unpredictable_NVNV1 => { return(C47PickNVNV1()) },
      Unpredictable_RESBPMASK => { return(C47PickRESBPMASK()) },
      Unpredictable_RESTnSZ => { return(C47PickRESTnSZ()) },
      Unpredictable_RESWPMASK => { return(C47PickRESWPMASK()) },
      Unpredictable_S2RESMEMATTR => { return(C47PickS2RESMEMATTR()) },
      Unpredictable_SMD => { return(C47PickSMD()) },
      Unpredictable_Shareability => { return(C47PickShareability()) },
      Unpredictable_VMSR => { return(C47PickVMSR()) },
      Unpredictable_WBOVERLAPLD => { return(C47PickWBOVERLAPLD()) },
      Unpredictable_WBOVERLAPST => { return(C47PickWBOVERLAPST()) },
      _ => { assert(false); return(Constraint_NONE) }
    }
}
