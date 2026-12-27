import Narayana.Symmetry

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def Point (n k : Nat) (s : Pt) : Prop := Good (k-1) (n-k) s

def arcAt (n k : Nat) (s : Pt) : Nat := mingarc (n-k) s

def exchange (n k : Nat) (s : Pt) : Pt := tau (k-1) (n-k) s

theorem allK_exchange_conditional (r : Nat) (hb : Balanced (tableFor r)) (m : Nat) :
    Exchanges r m (tau r m) := fun _ h => point_result r hb m h

theorem allK_involution_conditional {k n : Nat} (hb : Balanced (tableFor (k-1))) {s : Pt}
    (h : Point n k s) :
    Point n k (exchange n k s) ∧ exchange n k (exchange n k s) = s ∧
    skip (exchange n k s) = arcAt n k s ∧ arcAt n k (exchange n k s) = skip s :=
  point_result (k-1) hb (n-k) h

theorem allK_symmetry_conditional (r : Nat) (hb : Balanced (tableFor r)) (m : Nat) :
    (∀ a b, coeff r m a b = coeff r m b a) ∧ (∀ q t, Narayana r m q t = Narayana r m t q) :=
  exchangeSums (allK_exchange_conditional r hb m)

theorem allK_classical_conditional (r : Nat) (h : Symmetric r) (m : Nat) :
    Exchanges r m (tau r m) :=
  allK_exchange_conditional r (balanced_of_symmetric h) m

theorem extraLen {r : Nat} {w : List Bool} (dy : IsWord w r 0) :
    (mkLine r w).extra.length + (r+r+1) = (tableFor r).size := by
  rw [sizeFor,show (mkLine r w).extra = sift (fun j => !has j (insideOf r w)) (seq (cells r).length) from rfl,
    siftLength,← insideLen dy,← totOne (insideOf r w)]
  have a := splitCount (seq (cells r).length) (fun _ => true) (fun j => has j (insideOf r w))
  have b : total (seq (cells r).length) (fun j => if true && has j (insideOf r w) then 1 else 0) =
      total (insideOf r w) (fun j => if true then 1 else 0) :=
    transfer (seqUnique _) (insideUnique dy) (fun j => true && has j (insideOf r w)) (fun _ => true)
      (fun j => j) (fun j => j) (fun j _ p => ⟨hasMem.mp p,rfl,rfl⟩)
      (fun j m _ => ⟨inSeq.mpr (insideLt dy j m),hasMem.mpr m,rfl⟩)
  rw [b] at a
  have c : total (seq (cells r).length) (fun _ => if true then 1 else 0) = (cells r).length :=
    (totOne _).trans (seqLen _)
  rw [c,Nat.add_comm] at a
  exact a.symm

theorem fuel_formula (r m : Nat) :
    bound (tableFor r) m =
      (tableFor r).lines.length * 2^((tableFor r).size-(r+r+1)) * (m+1)^(tableFor r).size := by
  apply bound_uniform
  intro l h
  obtain ⟨dy,e⟩ := lineOut h
  have t := extraLen dy
  rw [← e] at t
  rw [← t,dropR]

#print axioms allK_exchange_conditional
#print axioms allK_involution_conditional
#print axioms allK_symmetry_conditional
#print axioms allK_classical_conditional
#print axioms extraLen
#print axioms fuel_formula
end Narayana
