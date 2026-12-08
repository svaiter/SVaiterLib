import SVaiterLib.Assumed
import SVaiterLib.Assumed.Proofs
import SVaiterLib.Semialgebraic.Finiteness.Cells
import SVaiterLib.Semialgebraic.Finiteness.Lojasiewicz
import SVaiterLib.Semialgebraic.Finiteness.Main
import SVaiterLib.Semialgebraic.Growth.IsLUB
import SVaiterLib.Semialgebraic.Growth.Main
import SVaiterLib.Semialgebraic.Growth.OneVar

/-!
# SVaiterLib

Shared Lean library of the formalized preprints of S. Vaiter (https://github.com/svaiter/mypubs), built on
Mathlib and TauCeti.

* `SVaiterLib.Assumed` — assumed literature results, one `Prop` class each, with **no instance**; registry,
  citations and status in `assumed.yaml`.
* `SVaiterLib.Assumed.Proofs` — proved instances of these classes.
* `SVaiterLib.Semialgebraic` — real semialgebraic geometry on top of TauCeti: polynomial growth, a Łojasiewicz
  inequality with polynomial weight, the finiteness theorem for closed and open semialgebraic sets
  (namespace `Semialgebraic`).
-/
