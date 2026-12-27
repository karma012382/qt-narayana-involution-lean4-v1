import WidthFive.Bijection
import WidthFour.Summation
namespace WidthFive
open WidthFour (through Built Fold Focus buildThrough throughFocus throughOff)
set_option maxHeartbeats 1000000
attribute [local irreducible] Ψ5 Ψ5_inv Φ5 τ
@[instance_reducible] def goodDec (s : Box) : Decidable (Good s) := by
  unfold Good
  infer_instance
@[instance_reducible] def clearDec (s : Bag) : Decidable (Clear s) := by
  unfold Clear
  infer_instance
@[instance_reducible] def validDec (n : Nat) (s : Box) : Decidable (Valid5 n s) :=
  @instDecidableAnd _ _ (goodDec _) (inferInstanceAs (Decidable (s.h+4=n)))
attribute [local instance] validDec

def sumNC (n : Nat) : Fold (NC n) :=
  fun f =>
    through n fun x => through n fun y => through n fun z => through n fun v =>
    through n fun p => through n fun q => through n fun r => through n fun s =>
      let l : Box := ⟨x,y,z,v,p,q,r,s,n-4⟩
      if h : Valid5 n l then f ⟨l,h⟩ else 0

theorem gated (n : Nat) (l : Box) :
    Built (fun f : NC n → Nat => if h : Valid5 n l then f ⟨l,h⟩ else 0) := by
  unfold dite
  cases validDec n l with
  | isTrue h => exact Built.point (⟨l,h⟩ : NC n)
  | isFalse _ => exact Built.empty

theorem finiteNC (n : Nat) : Built (sumNC n) := by
  unfold sumNC
  apply buildThrough; intro x
  apply buildThrough; intro y
  apply buildThrough; intro z
  apply buildThrough; intro v
  apply buildThrough; intro p
  apply buildThrough; intro q
  apply buildThrough; intro r
  apply buildThrough; intro s

  exact gated n ⟨x,y,z,v,p,q,r,s,n-4⟩

theorem onceNC (n : Nat) (l : NC n) : Focus (sumNC n) l := by
  intro f off
  obtain ⟨⟨xy,yz,zv,pq,qr,rs,sh,_,_,_,vs⟩,hn⟩ := l.property
  have hh : l.val.h ≤ n := (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_of_eq hn))
  have hs := Nat.le_trans sh hh
  have hr := Nat.le_trans rs hs
  have hq := Nat.le_trans qr hr
  have hp := Nat.le_trans pq hq
  have hv := Nat.le_trans (Nat.le_of_lt vs) hs
  have hz := Nat.le_trans zv hv
  have hy := Nat.le_trans yz hz
  have hx := Nat.le_trans xy hy
  have eqh : n-4 = l.val.h :=
    (congrArg (fun i => i-4) (hn.symm.trans (Nat.add_comm _ _))).trans (drop 4 _)
  unfold sumNC
  refine Eq.trans (throughFocus hx _ ?_) ?_
  · intro x ne
    apply throughOff; intro y
    apply throughOff; intro z
    apply throughOff; intro v
    apply throughOff; intro p
    apply throughOff; intro q
    apply throughOff; intro r
    apply throughOff; intro s
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.x) e))
    · rfl
  refine Eq.trans (throughFocus hy _ ?_) ?_
  · intro y ne
    apply throughOff; intro z
    apply throughOff; intro v
    apply throughOff; intro p
    apply throughOff; intro q
    apply throughOff; intro r
    apply throughOff; intro s
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.y) e))
    · rfl
  refine Eq.trans (throughFocus hz _ ?_) ?_
  · intro z ne
    apply throughOff; intro v
    apply throughOff; intro p
    apply throughOff; intro q
    apply throughOff; intro r
    apply throughOff; intro s
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.z) e))
    · rfl
  refine Eq.trans (throughFocus hv _ ?_) ?_
  · intro v ne
    apply throughOff; intro p
    apply throughOff; intro q
    apply throughOff; intro r
    apply throughOff; intro s
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.v) e))
    · rfl
  refine Eq.trans (throughFocus hp _ ?_) ?_
  · intro p ne
    apply throughOff; intro q
    apply throughOff; intro r
    apply throughOff; intro s
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.p) e))
    · rfl
  refine Eq.trans (throughFocus hq _ ?_) ?_
  · intro q ne
    apply throughOff; intro r
    apply throughOff; intro s
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.q) e))
    · rfl
  refine Eq.trans (throughFocus hr _ ?_) ?_
  · intro r ne
    apply throughOff; intro s
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.r) e))
    · rfl
  refine Eq.trans (throughFocus hs _ ?_) ?_
  · intro s ne
    dsimp only
    split
    · exact off _ (fun e => ne (congrArg (fun b : NC n => b.val.s) e))
    · rfl

  dsimp only
  rw [eqh]
  change (if h : Valid5 n l.val then f ⟨l.val,h⟩ else 0) = f l
  rw [dite_eq_left l.property]
  rfl

theorem reindex {n : Nat} (f g : NC n → Nat) (h : ∀ x, f x = g (τ x)) :
    sumNC n f = sumNC n g := by
  apply (finiteNC n).reindex (onceNC n) τ involution
    (fun x y => decide (x.val = y.val)) _ _ f g h
  · intro x
    exact decide_eq_true rfl
  · intro x y e
    exact subEq (of_decide_eq_true e)

def count (n a b : Nat) : Nat :=
  sumNC n (fun x => if skip x.val = a ∧ mingarc x.val = b then 1 else 0)
def Narayana (n q t : Nat) : Nat :=
  sumNC n (fun x => q ^ skip x.val * t ^ mingarc x.val)

theorem countSymm (n a b : Nat) : count n a b = count n b a := by
  apply reindex
  intro x
  rw [swapSkip,swapMingarc]
  by_cases h : skip x.val = a ∧ mingarc x.val = b
  · rw [ite_eq_left h,ite_eq_left (And.intro h.2 h.1)]
  · rw [ite_eq_right h,ite_eq_right (show ¬ (mingarc x.val = b ∧ skip x.val = a)
      from fun e => h ⟨e.2,e.1⟩)]

theorem narayanaSymm (n q t : Nat) : Narayana n q t = Narayana n t q := by
  apply reindex
  intro x
  rw [swapSkip,swapMingarc,Nat.mul_comm]

theorem nonempty (n : Nat) (hn : 5 ≤ n) : Nonempty (NC n) := by
  obtain ⟨u,e⟩ := Nat.le.dest hn
  have step : 1 ≤ u+1 := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨⟨⟨0,0,0,0,1,1,1,1,u+1⟩,?_,?_⟩⟩
  · exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,
      Nat.le_refl _,step,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  · exact (Nat.add_comm u 5).trans e

#print axioms onceNC
#print axioms countSymm
#print axioms narayanaSymm
#print axioms nonempty
end WidthFive
