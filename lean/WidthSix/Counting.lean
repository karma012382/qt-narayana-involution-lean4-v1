import WidthSix.Exchange
namespace WidthSix
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open WidthFour

abbrev Poly6 (n : Nat) := {s : Box // Valid6 n s}
@[instance_reducible] def validDec (n : Nat) (s : Box) : Decidable (Valid6 n s) := by
  unfold Valid6 Good; infer_instance
attribute [local instance] validDec

def sum6 (n : Nat) : Fold (Poly6 n) :=
  fun f =>
    through (n-6) fun y5 => through y5 fun y4 => through y4 fun y3 =>
    through y3 fun y2 => through y2 fun y1 =>
    through y5 fun x5 => through (min x5 y4) fun x4 =>
    through (min x4 y3) fun x3 => through (min x3 y2) fun x2 => through (min x2 y1) fun x1 =>
      let s := Box.mk x1 x2 x3 x4 x5 (y1+1) (y2+1) (y3+1) (y4+1) (y5+1) (n-5)
      if h : Valid6 n s then f ⟨s,h⟩ else 0

theorem single (n : Nat) (s : Box) :
    Built (fun f : Poly6 n → Nat => if h : Valid6 n s then f ⟨s,h⟩ else 0) := by
  unfold dite
  cases validDec n s with
  | isTrue h => exact Built.point (⟨s,h⟩ : Poly6 n)
  | isFalse _ => exact Built.empty

theorem finite6 (n : Nat) : Built (sum6 n) := by
  unfold sum6
  apply buildThrough; intro y5
  apply buildThrough; intro y4
  apply buildThrough; intro y3
  apply buildThrough; intro y2
  apply buildThrough; intro y1
  apply buildThrough; intro x5
  apply buildThrough; intro x4
  apply buildThrough; intro x3
  apply buildThrough; intro x2
  apply buildThrough; intro x1
  exact single n _

theorem atMin {a b c : Nat} (h : a ≤ b) (k : a ≤ c) : a ≤ min b c := by
  rw [Nat.min_def]; split; exact h; exact k

theorem once6 (n : Nat) (a : Poly6 n) : Focus (sum6 n) a := by
  intro f off
  obtain ⟨g,e⟩ := a.property
  obtain ⟨x1,x2,x3,x4,p1,p2,p3,p4,p5,d1,stepTwo,d3,d4,d5⟩ := g
  have hh : n-5 = a.val.h := (congrArg (· - 5) e.symm).trans (dropR _ _)
  obtain ⟨y1,u1⟩ := Nat.le.dest (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) d1)
  rw [Nat.add_comm] at u1
  have keyFirst : a.val.x1 ≤ y1 := Nat.le_of_succ_le_succ (Nat.le_trans d1 (Nat.le_of_eq u1.symm))
  obtain ⟨y2,u2⟩ := Nat.le.dest (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) stepTwo)
  rw [Nat.add_comm] at u2
  have k2 : a.val.x2 ≤ y2 := Nat.le_of_succ_le_succ (Nat.le_trans stepTwo (Nat.le_of_eq u2.symm))
  obtain ⟨y3,u3⟩ := Nat.le.dest (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) d3)
  rw [Nat.add_comm] at u3
  have k3 : a.val.x3 ≤ y3 := Nat.le_of_succ_le_succ (Nat.le_trans d3 (Nat.le_of_eq u3.symm))
  obtain ⟨y4,u4⟩ := Nat.le.dest (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) d4)
  rw [Nat.add_comm] at u4
  have k4 : a.val.x4 ≤ y4 := Nat.le_of_succ_le_succ (Nat.le_trans d4 (Nat.le_of_eq u4.symm))
  obtain ⟨y5,u5⟩ := Nat.le.dest (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) d5)
  rw [Nat.add_comm] at u5
  have k5 : a.val.x5 ≤ y5 := Nat.le_of_succ_le_succ (Nat.le_trans d5 (Nat.le_of_eq u5.symm))
  have hp5 : y5 ≤ n-6 := by
    obtain ⟨k,t⟩ := Nat.le.dest (Nat.le_trans (Nat.le_of_eq u5) p5)
    have w : n = (y5+k)+6 := by
      rw [← e,← t,Nat.succ_add]
    rw [w,dropR]; exact Nat.le_add_right _ _
  have hp1 : y1 ≤ y2 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq u1) (Nat.le_trans p1 (Nat.le_of_eq u2.symm)))
  have hx1 := atMin x1 keyFirst
  have hp2 : y2 ≤ y3 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq u2) (Nat.le_trans p2 (Nat.le_of_eq u3.symm)))
  have hx2 := atMin x2 k2
  have hp3 : y3 ≤ y4 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq u3) (Nat.le_trans p3 (Nat.le_of_eq u4.symm)))
  have hx3 := atMin x3 k3
  have hp4 : y4 ≤ y5 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq u4) (Nat.le_trans p4 (Nat.le_of_eq u5.symm)))
  have hx4 := atMin x4 k4
  have hx5 := k5
  unfold sum6
  refine Eq.trans (throughFocus hp5 _ ?_) ?_
  · intro w ne
    apply throughOff; intro bp4
    apply throughOff; intro bp3
    apply throughOff; intro bp2
    apply throughOff; intro bp1
    apply throughOff; intro bx5
    apply throughOff; intro bx4
    apply throughOff; intro bx3
    apply throughOff; intro bx2
    apply throughOff; intro bx1
    dsimp only
    split
    · exact off _ (fun eq => ne (Nat.succ.inj ((congrArg (fun b : Poly6 n => b.val.p5) eq).trans u5.symm)))
    · rfl
  refine Eq.trans (throughFocus hp4 _ ?_) ?_
  · intro w ne
    apply throughOff; intro bp3
    apply throughOff; intro bp2
    apply throughOff; intro bp1
    apply throughOff; intro bx5
    apply throughOff; intro bx4
    apply throughOff; intro bx3
    apply throughOff; intro bx2
    apply throughOff; intro bx1
    dsimp only
    split
    · exact off _ (fun eq => ne (Nat.succ.inj ((congrArg (fun b : Poly6 n => b.val.p4) eq).trans u4.symm)))
    · rfl
  refine Eq.trans (throughFocus hp3 _ ?_) ?_
  · intro w ne
    apply throughOff; intro bp2
    apply throughOff; intro bp1
    apply throughOff; intro bx5
    apply throughOff; intro bx4
    apply throughOff; intro bx3
    apply throughOff; intro bx2
    apply throughOff; intro bx1
    dsimp only
    split
    · exact off _ (fun eq => ne (Nat.succ.inj ((congrArg (fun b : Poly6 n => b.val.p3) eq).trans u3.symm)))
    · rfl
  refine Eq.trans (throughFocus hp2 _ ?_) ?_
  · intro w ne
    apply throughOff; intro bp1
    apply throughOff; intro bx5
    apply throughOff; intro bx4
    apply throughOff; intro bx3
    apply throughOff; intro bx2
    apply throughOff; intro bx1
    dsimp only
    split
    · exact off _ (fun eq => ne (Nat.succ.inj ((congrArg (fun b : Poly6 n => b.val.p2) eq).trans u2.symm)))
    · rfl
  refine Eq.trans (throughFocus hp1 _ ?_) ?_
  · intro w ne
    apply throughOff; intro bx5
    apply throughOff; intro bx4
    apply throughOff; intro bx3
    apply throughOff; intro bx2
    apply throughOff; intro bx1
    dsimp only
    split
    · exact off _ (fun eq => ne (Nat.succ.inj ((congrArg (fun b : Poly6 n => b.val.p1) eq).trans u1.symm)))
    · rfl
  refine Eq.trans (throughFocus hx5 _ ?_) ?_
  · intro w ne
    apply throughOff; intro bx4
    apply throughOff; intro bx3
    apply throughOff; intro bx2
    apply throughOff; intro bx1
    dsimp only
    split
    · exact off _ (fun eq => ne (congrArg (fun b : Poly6 n => b.val.x5) eq))
    · rfl
  refine Eq.trans (throughFocus hx4 _ ?_) ?_
  · intro w ne
    apply throughOff; intro bx3
    apply throughOff; intro bx2
    apply throughOff; intro bx1
    dsimp only
    split
    · exact off _ (fun eq => ne (congrArg (fun b : Poly6 n => b.val.x4) eq))
    · rfl
  refine Eq.trans (throughFocus hx3 _ ?_) ?_
  · intro w ne
    apply throughOff; intro bx2
    apply throughOff; intro bx1
    dsimp only
    split
    · exact off _ (fun eq => ne (congrArg (fun b : Poly6 n => b.val.x3) eq))
    · rfl
  refine Eq.trans (throughFocus hx2 _ ?_) ?_
  · intro w ne
    apply throughOff; intro bx1
    dsimp only
    split
    · exact off _ (fun eq => ne (congrArg (fun b : Poly6 n => b.val.x2) eq))
    · rfl
  refine Eq.trans (throughFocus hx1 _ ?_) ?_
  · intro w ne
    dsimp only
    split
    · exact off _ (fun eq => ne (congrArg (fun b : Poly6 n => b.val.x1) eq))
    · rfl
  dsimp only
  rw [u1,u2,u3,u4,u5,hh]
  exact dite_eq_left a.property

def sw {n : Nat} (F : Box → Box)
    (h : ∀ a : Poly6 n, Valid6 n (F a.val)) (a : Poly6 n) : Poly6 n := ⟨F a.val,h a⟩

theorem swInv {n : Nat} (F : Box → Box) (h : ∀ a : Poly6 n, Valid6 n (F a.val))
    (i : ∀ a : Poly6 n, F (F a.val) = a.val) (a : Poly6 n) : sw F h (sw F h a) = a := by
  have he : ∀ u v : Poly6 n, u.val = v.val → u=v := by
    rintro ⟨x,_⟩ ⟨y,_⟩ t
    change x=y at t
    cases t; rfl
  exact he _ _ (i a)

theorem sumEq6 {n : Nat} (F : Box → Box) (h : ∀ a : Poly6 n, Valid6 n (F a.val))
    (i : ∀ a : Poly6 n, F (F a.val) = a.val)
    (f g : Poly6 n → Nat) (e : ∀ x, f x = g (sw F h x)) :
    sum6 n f = sum6 n g := by
  apply (finite6 n).reindex (once6 n) (sw F h) (swInv F h i)
    (fun x y => decide (x.val = y.val)) _ _ f g e
  · intro x; exact decide_eq_true rfl
  · rintro ⟨x,_⟩ ⟨y,_⟩ e
    have t : x=y := of_decide_eq_true e
    cases t; rfl

def count (n a b : Nat) := sum6 n (fun s => if skip s.val = a ∧ mingarc s.val = b then 1 else 0)
def Narayana (n q t : Nat) := sum6 n (fun s => q ^ skip s.val * t ^ mingarc s.val)
theorem hitSwap {u v a b p q : Nat} (e : p = v) (k : q = u) :
    (if u=a ∧ v=b then 1 else 0 : Nat) = (if p=b ∧ q=a then 1 else 0) := by
  rw [e,k]
  by_cases h : u = a ∧ v = b
  · rw [ite_eq_left h,ite_eq_left (And.intro h.2 h.1)]
  · rw [ite_eq_right h,ite_eq_right (fun t : v = b ∧ u = a => h ⟨t.2,t.1⟩)]

theorem transport (n : Nat) (F : Box → Box)
    (h : ∀ a : Poly6 n, Valid6 n (F a.val) ∧ F (F a.val) = a.val ∧
      skip (F a.val) = mingarc a.val ∧ mingarc (F a.val) = skip a.val) :
    (∀ a b, count n a b = count n b a) ∧
    (∀ q t, Narayana n q t = Narayana n t q) := by
  have s := sumEq6 (n := n) F (fun a => (h a).1) (fun a => (h a).2.1)
  constructor
  · intro a b
    apply s
    intro x
    dsimp only [sw]
    exact hitSwap (h x).2.2.1 (h x).2.2.2
  · intro q t
    apply s
    intro x
    dsimp only [sw]
    rw [(h x).2.2.1,(h x).2.2.2,Nat.mul_comm]

theorem symmetry (n : Nat) :
    (∀ a b, count n a b = count n b a) ∧
    (∀ q t, Narayana n q t = Narayana n t q) := by
  apply transport n τ6
  intro a
  obtain ⟨g,i,u,v,_⟩ := exchange a.property
  exact ⟨g,i,u,v⟩

theorem countSymm (n a b : Nat) : count n a b = count n b a := (symmetry n).1 a b
theorem narayanaSymm (n q t : Nat) : Narayana n q t = Narayana n t q := (symmetry n).2 q t

#print axioms once6
#print axioms countSymm
#print axioms narayanaSymm
end WidthSix
