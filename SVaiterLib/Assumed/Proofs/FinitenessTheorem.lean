import SVaiterLib.Assumed.FinitenessTheorem
import SVaiterLib.Semialgebraic.Finiteness.Main

/-!
# Proof of the assumed result `Assumed.FinitenessTheorem`

From `Semialgebraic.exists_eq_iUnion_iInter_nonneg` (`SVaiterLib/Semialgebraic/Finiteness/Main.lean`), which
rests on a Łojasiewicz inequality with polynomial weight (`Semialgebraic.exists_lojasiewicz`).
-/

namespace SVaiterLib.Assumed

/-- `Assumed.FinitenessTheorem` is proved. -/
instance instFinitenessTheorem : FinitenessTheorem :=
  ⟨fun hs hc => _root_.Semialgebraic.exists_eq_iUnion_iInter_nonneg hs hc⟩

end SVaiterLib.Assumed
