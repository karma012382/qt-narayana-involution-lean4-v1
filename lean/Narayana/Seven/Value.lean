import Narayana.Seven.Flat

namespace Narayana.Seven
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem value7 : Nat.beq (tree.eval R7 T7 false) (tree.eval R7 T7 true) = true := by decide +kernel
#print axioms value7
end Narayana.Seven
