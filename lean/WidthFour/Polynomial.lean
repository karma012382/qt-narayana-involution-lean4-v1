import WidthFour.Summation
import WidthFour.Involution
namespace WidthFour
attribute [local instance] partDec

def sumNC (n : Nat) : Fold (NC n) :=
  fun f =>
    through n fun x => through n fun y => through n fun z =>
    through n fun i => through n fun j => through n fun k =>
      let a : Arcs := ⟨x,y,z,i,j,k⟩
      if h : Partition n a then f ⟨a,h⟩ else 0

theorem gated (n : Nat) (a : Arcs) :
    Built (fun f : NC n → Nat => if h : Partition n a then f ⟨a,h⟩ else 0) := by
  unfold dite
  cases partDec n a with
  | isTrue h => exact Built.point (⟨a,h⟩ : NC n)
  | isFalse _ => exact Built.empty

theorem finiteNC (n : Nat) : Built (sumNC n) := by
  unfold sumNC
  apply buildThrough; intro x
  apply buildThrough; intro y
  apply buildThrough; intro z
  apply buildThrough; intro i
  apply buildThrough; intro j
  apply buildThrough; intro k
  exact gated n ⟨x,y,z,i,j,k⟩

theorem onceNC (n : Nat) (a : NC n) : Focus (sumNC n) a := by
  intro f off
  obtain ⟨_,_,_,xi,yj,zk,hi,hj,hk,_⟩ := a.property
  have hx := Nat.le_trans (Nat.le_of_lt xi) hi
  have hy := Nat.le_trans (Nat.le_of_lt yj) hj
  have hz := Nat.le_trans (Nat.le_of_lt zk) hk
  unfold sumNC
  refine Eq.trans (throughFocus hx _ ?_) ?_
  · intro x ne
    apply throughOff; intro y
    apply throughOff; intro z
    apply throughOff; intro i
    apply throughOff; intro j
    apply throughOff; intro k
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.x) e))
    · rfl
  refine Eq.trans (throughFocus hy _ ?_) ?_
  · intro y ne
    apply throughOff; intro z
    apply throughOff; intro i
    apply throughOff; intro j
    apply throughOff; intro k
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.y) e))
    · rfl
  refine Eq.trans (throughFocus hz _ ?_) ?_
  · intro z ne
    apply throughOff; intro i
    apply throughOff; intro j
    apply throughOff; intro k
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.z) e))
    · rfl
  refine Eq.trans (throughFocus hi _ ?_) ?_
  · intro i ne
    apply throughOff; intro j
    apply throughOff; intro k
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.i) e))
    · rfl
  refine Eq.trans (throughFocus hj _ ?_) ?_
  · intro j ne
    apply throughOff; intro k
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.j) e))
    · rfl
  refine Eq.trans (throughFocus hk _ ?_) ?_
  · intro k ne

    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.k) e))
    · rfl
  dsimp only
  rw [dite_eq_left a.property]
  rfl

theorem ncReindex {n : Nat} (f g : NC n → Nat) (h : ∀ x, f x = g (τ x)) :
    sumNC n f = sumNC n g := by
  apply (finiteNC n).reindex (onceNC n) τ involution
    (fun x y => decide (x.val = y.val)) _ _ f g h
  · intro x
    exact decide_eq_true rfl
  · intro x y e
    exact subEq (of_decide_eq_true e)

def coeff (n i j : Nat) : Nat :=
  sumNC n (fun a => if a.skip = i ∧ a.mingarc = j then 1 else 0)

def Narayana (n q t : Nat) : Nat :=
  sumNC n (fun a => q ^ a.skip * t ^ a.mingarc)

theorem coeffSymm (n i j : Nat) : coeff n i j = coeff n j i := by
  apply ncReindex
  intro x
  rw [swapSkip,swapMingarc]
  by_cases h : x.skip = i ∧ x.mingarc = j
  · rw [ite_eq_left h,ite_eq_left (And.intro h.2 h.1)]
  · rw [ite_eq_right h,ite_eq_right (show ¬ (x.mingarc = j ∧ x.skip = i)
      from fun a => h ⟨a.2,a.1⟩)]

theorem narayanaSymm (n q t : Nat) : Narayana n q t = Narayana n t q := by
  apply ncReindex
  intro x
  rw [swapSkip,swapMingarc,Nat.mul_comm]

theorem main (n : Nat) (hn : 4 ≤ n) :
    (∀ s : NC n, Φinv (Φ s) = s) ∧ (∀ l : Pentagon n, Φ (Φinv l) = l) ∧
    (∀ s : NC n, τ (τ s) = s ∧ (τ s).skip = s.mingarc ∧ (τ s).mingarc = s.skip) ∧
    (∀ i j, coeff n i j = coeff n j i) ∧ (∀ q t, Narayana n q t = Narayana n t q) :=
  ⟨leftInverse,rightInverse,exchangeAll n hn,coeffSymm n,narayanaSymm n⟩

#print axioms onceNC
#print axioms ncReindex
#print axioms coeffSymm
#print axioms narayanaSymm
#print axioms main
end WidthFour
