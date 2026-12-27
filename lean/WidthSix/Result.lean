import WidthSix.Finite
import WidthSix.Factors
import WidthSix.Trace
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem result (n : Nat) (hn : 6 ≤ n) :
    (∃ s, Valid6 n s) ∧
    (∀ s, Valid6 n s → Valid6 n (τ6 s) ∧ τ6 (τ6 s) = s ∧
      skip (τ6 s) = mingarc s ∧ mingarc (τ6 s) = skip s ∧
      area (τ6 s) = bounce s ∧ bounce (τ6 s) = area s) ∧
    (∀ a b, count n a b = count n b a) ∧
    (∀ q t, Narayana n q t = Narayana n t q) :=
  ⟨⟨witness n,present n hn⟩,fun _ h => exchange h,symmetry n⟩

#print axioms result
#print axioms τ6
#print axioms count
#print axioms clearedIdentity
#print axioms firstReturn
#print axioms everyFront
#print axioms everyBack
#print axioms mateOK
#print axioms balance
#print axioms Trace.replay
#print axioms tilted10
end WidthSix
