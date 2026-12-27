import Narayana.Seven.Tree
import Narayana.Seven.Data

namespace Narayana.Seven
open WidthFour WidthSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def R7 : Radix := ⟨38,36,116⟩
theorem flat7 : sortI (tree.flat [] []) = numbered 0 T7.lines := by decide +kernel
theorem small7 : every T7.lines (smallLine R7 T7 false) = true := by decide +kernel
theorem terms7 : termCount T7 = 141733920768 := by decide +kernel
theorem cap7 : termCount T7 < R7.cap := by rw [terms7]; decide +kernel
#print axioms flat7
#print axioms small7
#print axioms terms7
#print axioms cap7
end Narayana.Seven
