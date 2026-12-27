import WidthFour.Statistics
namespace WidthFour

def toPoly {n : Nat} (s : NC n) : Poly n :=
  let h := arcCoordinates n _ s.property
  ⟨coords n s.val,h.1,h.2.1⟩

def fromPoly {n : Nat} (s : Poly n) : NC n :=
  ⟨links s.val,by
    have t := (boxCoordinates s.val s.property.1).1
    rw [s.property.2] at t
    exact t⟩

theorem toFrom {n : Nat} (s : Poly n) : toPoly (fromPoly s) = s := by
  apply subEq
  change coords n (links s.val) = s.val
  have c := (boxCoordinates s.val s.property.1).2
  rw [s.property.2] at c
  exact c

theorem fromTo {n : Nat} (s : NC n) : fromPoly (toPoly s) = s :=
  subEq (arcCoordinates n s.val s.property).2.2

def Φ {n : Nat} (s : NC n) : Pentagon n := polyPhi (toPoly s)
def Φinv {n : Nat} (l : Pentagon n) : NC n := fromPoly (polyPsi l)
def τ {n : Nat} (s : NC n) : NC n := Φinv (mirror (Φ s))

theorem phiFormula {n : Nat} (s : NC n) : (Φ s).val = phi n s.val := rfl
theorem psiFormula {n : Nat} (l : Pentagon n) : (Φinv l).val = psi l.val := rfl
theorem tauFormula {n : Nat} (s : NC n) : (τ s).val = tau n s.val :=
  (psiFormula (mirror (Φ s))).trans (congrArg (fun l => psi (reflect l)) (phiFormula s))

theorem leftInverse {n : Nat} (s : NC n) : Φinv (Φ s) = s := by
  unfold Φ Φinv
  rw [polyLeft,fromTo]

theorem rightInverse {n : Nat} (l : Pentagon n) : Φ (Φinv l) = l := by
  unfold Φ Φinv
  rw [toFrom,polyRight]

theorem bijection (n : Nat) :
    (∀ s : NC n, Φinv (Φ s) = s) ∧ (∀ l : Pentagon n, Φ (Φinv l) = l) :=
  ⟨leftInverse,rightInverse⟩

theorem tauImage {n : Nat} (s : NC n) : Φ (τ s) = mirror (Φ s) := rightInverse _

theorem involution {n : Nat} (s : NC n) : τ (τ s) = s := by
  unfold τ
  rw [rightInverse,mirrorInvolution,leftInverse]

def NC.skip {n : Nat} (s : NC n) := arcSkip s.val
def NC.mingarc {n : Nat} (s : NC n) := arcMingarc n s.val

theorem phiWeight {n : Nat} (s : NC n) :
    wtQ (Φ s).val = s.skip ∧ wtT (Φ s).val = s.mingarc := by
  have a := arcStats n s.val s.property
  have b := encodeWeight (coords n s.val) (arcCoordinates n s.val s.property).1
  exact ⟨b.2.1.trans a.1.symm,b.2.2.trans a.2.symm⟩

theorem swapSkip {n : Nat} (s : NC n) : (τ s).skip = s.mingarc := by
  have h := (phiWeight (τ s)).1.symm
  rw [tauImage] at h
  exact h.trans ((reflectQ _).trans (phiWeight s).2)

theorem swapMingarc {n : Nat} (s : NC n) : (τ s).mingarc = s.skip := by
  have h := (phiWeight (τ s)).2.symm
  rw [tauImage] at h
  exact h.trans ((reflectT _).trans (phiWeight s).1)

theorem exchangeAll (n : Nat) (_hn : 4 ≤ n) (s : NC n) :
    τ (τ s) = s ∧ (τ s).skip = s.mingarc ∧ (τ s).mingarc = s.skip :=
  ⟨involution s,swapSkip s,swapMingarc s⟩

def witness (n : Nat) (hn : 4 ≤ n) : NC n :=
  Φinv (n := n) ⟨⟨n-4,0,0,0,0,0,0,0,0,0⟩,
    ⟨.inl rfl,.inl rfl,.inl rfl,.inl rfl,.inl rfl⟩,rejoinR hn⟩

theorem sizeLower {n : Nat} (s : NC n) : 4 ≤ n :=
  Nat.le_trans (Nat.le_add_left 4 (mass (Φ s).val)) (Nat.le_of_eq (Φ s).property.2)

#print axioms bijection
#print axioms tauFormula
#print axioms exchangeAll
#print axioms witness
end WidthFour
