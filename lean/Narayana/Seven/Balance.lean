import Narayana.Seven.Value
import Narayana.Seven.Same

namespace Narayana.Seven
open WidthFour WidthSix
theorem balanced7 : Balanced (tableFor 6) := by
  rw [table7]
  refine balanced_of_value R7 T7 false small7 cap7 ?_
  rw [← treeValue tree flat7 false,← treeValue tree flat7 true]
  exact Nat.eq_of_beq_eq_true value7
#print axioms balanced7
end Narayana.Seven
