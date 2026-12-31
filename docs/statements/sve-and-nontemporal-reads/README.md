# SVE loads and loads with a non-temporal hint

Nine frozen modules. Loads with a non-temporal hint have access kinds of their own since patch 020 of the model.
Six modules sort these kinds where the ordinary kinds of the same instructions already stand. In the memory model
an event says whether it comes from an SVE load, from an SVE store or from a load with the hint. The rules then follow Arm's manual:

* two reads of the same place, one of them from an SVE load, are not ordered by the hazard rule;
* an address dependency between two SVE vector loads, or into a load with the hint, gives no order by itself;
* the hazard rule gives no order to a later write either if this write comes from an SVE store (note in B2.3.7).

`sve-and-nontemporal-reads.diff` is the signed difference.
