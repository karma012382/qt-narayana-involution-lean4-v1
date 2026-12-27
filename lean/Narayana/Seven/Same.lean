import Narayana.Seven.Data

namespace Narayana.Seven
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem table7 : tableFor 6 = T7 := by decide +kernel
#print axioms table7
end Narayana.Seven
