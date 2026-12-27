import Narayana.Polyomino
import Narayana.Seven.Balance

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def start7 : Pt := ⟨tab 6 (fun _ => 0),tab 6 (fun _ => 1)⟩

theorem width7_nonempty (n : Nat) : Point n 7 start7 := present 6 (n-7)

theorem width7_involution {n : Nat} (_ : 7 ≤ n) {s : Pt} (h : Point n 7 s) :
    Point n 7 (exchange n 7 s) ∧ exchange n 7 (exchange n 7 s) = s ∧
    skip (exchange n 7 s) = arcAt n 7 s ∧ arcAt n 7 (exchange n 7 s) = skip s :=
  allK_involution_conditional (k := 7) (n := n) Seven.balanced7 h

theorem width7_exchanges (m : Nat) : Exchanges 6 m (tau 6 m) :=
  allK_exchange_conditional 6 Seven.balanced7 m

theorem width7_coefficients (m a b : Nat) : coeff 6 m a b = coeff 6 m b a :=
  (exchangeSums (width7_exchanges m)).1 a b

theorem width7_values (m q t : Nat) : Narayana 6 m q t = Narayana 6 m t q :=
  (exchangeSums (width7_exchanges m)).2 q t

theorem width7_partitions (m : Nat) {A : List Arc} (h : NC 6 m A) :
    NC 6 m (ncTau 6 m A) ∧ ncTau 6 m (ncTau 6 m A) = A ∧
    ncSkip (ncTau 6 m A) = ncMingarc (m+1+6) A ∧ ncMingarc (m+1+6) (ncTau 6 m A) = ncSkip A :=
  nc_exchange_conditional 6 Seven.balanced7 m h

theorem width7_polyominoes (m : Nat) {s : Pt} (h : Good 6 m s) :
    Good 6 m (tau 6 m s) ∧ tau 6 m (tau 6 m s) = s ∧
    area m (tau 6 m s) = bounce 6 m s ∧ bounce 6 m (tau 6 m s) = area m s :=
  poly_exchange_conditional 6 Seven.balanced7 m h

theorem width7_fuel (m : Nat) : bound (tableFor 6) m = 141733920768 * (m+1)^43 := by
  rw [Seven.table7,bound,Seven.terms7,show Seven.T7.size = 43 from rfl]

theorem width7_classical : Symmetric 6 := (symmetric_iff_balanced 6).mpr Seven.balanced7

#print axioms Seven.balanced7
#print axioms width7_nonempty
#print axioms width7_involution
#print axioms width7_exchanges
#print axioms width7_coefficients
#print axioms width7_values
#print axioms width7_partitions
#print axioms width7_polyominoes
#print axioms width7_fuel
#print axioms width7_classical
end Narayana
