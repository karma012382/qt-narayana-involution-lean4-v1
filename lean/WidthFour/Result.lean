import WidthFour.Polynomial
import WidthFour.Pentagon
import WidthFour.Ranks
import WidthFour.Polyomino
import WidthFour.Finite

namespace WidthFour

theorem chordCount {n : Nat} (l : Pentagon n) : mass l.val = n-4 :=
  (dropR (mass l.val) 4).symm.trans (congrArg (fun m => m-4) l.property.2)

theorem chordImage {n : Nat} (s : NC n) :
    mass (Φ s).val = n-4 ∧
    (∀ a b, cross a b → Free (mult (Φ s).val a) (mult (Φ s).val b)) ∧
    wtQ (Φ s).val = s.skip ∧ wtT (Φ s).val = s.mingarc :=
  ⟨chordCount _,(geometric _).mp (Φ s).property.1,phiWeight s⟩

theorem reflectedImage {n : Nat} (s : NC n) (a : Chord) :
    mult (Φ (τ s)).val (mirrorChord a) = mult (Φ s).val a := by
  rw [tauImage]
  exact countAction _ a

theorem result (n : Nat) (hn : 4 ≤ n) :
    Nonempty (NC n) ∧
    (∀ s : NC n, Φinv (Φ s) = s) ∧ (∀ l : Pentagon n, Φ (Φinv l) = l) ∧
    (∀ s : NC n, τ (τ s) = s ∧ (τ s).skip = s.mingarc ∧ (τ s).mingarc = s.skip) ∧
    (∀ i j, coeff n i j = coeff n j i) ∧ (∀ q t, Narayana n q t = Narayana n t q) :=
  ⟨⟨witness n hn⟩,main n hn⟩

#print axioms result
#print axioms chordImage
#print axioms reflectedImage
#print axioms pairStats
#print axioms polySwap
#print axioms minimumRanks
#print axioms maximumRank
#print axioms n8
end WidthFour
