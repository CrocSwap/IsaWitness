# SVE loads and loads with a non-temporal hint

Nine frozen modules. Loads with a non-temporal hint have access kinds of their own since patch 020 of the model.
Six modules sort these kinds where the ordinary kinds of the same instructions already stand. In the memory model
an event says whether it comes from an SVE or SME load, from an ordinary vector load in streaming mode, from an SVE or
SME store or from a load with the hint. The rules then follow Arm's manual (DDI 0487, issue N.a), as we read it:

* two reads of the same place are not ordered by the hazard rule if one of them comes from an SVE load, an SME load or
  an ordinary vector load in streaming mode or if the later write comes from an SVE or SME store;
* an address dependency between two SVE vector loads, or into a load with the hint, gives no order by itself.

`sve-and-nontemporal-reads.diff` is the signed difference.
