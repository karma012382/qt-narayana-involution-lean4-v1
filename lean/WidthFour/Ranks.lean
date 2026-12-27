import WidthFour.Statistics
namespace WidthFour
set_option linter.unusedSimpArgs false

def before (x t : Nat) : Nat := if x < t then 1 else 0

def minimaBelow (s : Arcs) (t : Nat) :=
  (t-1) - (before s.i t + before s.j t + before s.k t)

theorem endpointMultiset (x y z p q r : Nat) (f : Nat → Nat) :
    let s := matchEnds x y z p q r
    f s.i + f s.j + f s.k = f p + f q + f r := by
  dsimp only
  unfold matchEnds
  split
  · dsimp only
    simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
  · split <;> split <;> dsimp only <;>
      (first | rfl | (simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl))

theorem minimumRanks (s : Arcs) (n : Nat) (h : Partition n s) :
    ∃ p q r, Order n s.x s.y s.z p q r ∧
      (∀ f : Nat → Nat, f s.i + f s.j + f s.k = f p + f q + f r) ∧
      (coords n s).p = minimaBelow s p ∧
      (coords n s).q = minimaBelow s q ∧
      (coords n s).r = minimaBelow s r := by
  obtain ⟨p,q,r,o,t⟩ := matchComplete _ h
  have e := (matchFacts o).2.1
  rw [t] at e
  have count : ∀ f : Nat → Nat, f s.i + f s.j + f s.k = f p + f q + f r := by
    intro f
    have a := endpointMultiset s.x s.y s.z p q r f
    rw [t] at a
    exact a
  refine ⟨p,q,r,o,count,?_,?_,?_⟩
  all_goals
    obtain ⟨_,_,_,pq,qr,_,_,_,_⟩ := o
    have pr := Nat.lt_trans pq qr
    rw [e]
    unfold minimaBelow
  · rw [count (fun x => before x p)]
    dsimp only [before,pack]
    rw [ite_eq_right (Nat.lt_irrefl p),ite_eq_right (Nat.lt_asymm pq),ite_eq_right (Nat.lt_asymm pr)]
    rfl
  · rw [count (fun x => before x q)]
    dsimp only [before,pack]
    rw [ite_eq_left pq,ite_eq_right (Nat.lt_irrefl q),ite_eq_right (Nat.lt_asymm qr)]
    rfl
  · rw [count (fun x => before x r)]
    dsimp only [before,pack]
    rw [ite_eq_left pr,ite_eq_left qr,ite_eq_right (Nat.lt_irrefl r)]
    rfl

def MaxRank (s : Arcs) (r m : Nat) : Prop :=
  m ≠ s.x ∧ m ≠ s.y ∧ m ≠ s.z ∧
  m = r + (before s.x m + before s.y m + before s.z m)

theorem maximumRank (s : Arcs) (n r : Nat) (h : Partition n s) :
    MaxRank s r (maximumAt s r) := by
  obtain ⟨_,xy,yz,_⟩ := h
  unfold maximumAt
  by_cases xr : s.x ≤ r
  · rw [advance xr]
    by_cases yr : s.y ≤ r+1
    · rw [advance yr]
      by_cases zr : s.z ≤ r+2
      · rw [advance zr]
        have zm : s.z < r+3 := Nat.lt_succ_of_le zr
        have ym := Nat.lt_trans yz zm
        have xm := Nat.lt_trans xy ym
        refine ⟨Nat.ne_of_gt xm,Nat.ne_of_gt ym,Nat.ne_of_gt zm,?_⟩
        unfold before
        rw [ite_eq_left xm,ite_eq_left ym,ite_eq_left zm]
      have zm := Nat.lt_of_not_le zr
      rw [stay zm]
      have ym : s.y < r+2 := Nat.lt_succ_of_le yr
      have xm := Nat.lt_trans xy ym
      refine ⟨Nat.ne_of_gt xm,Nat.ne_of_gt ym,Nat.ne_of_lt zm,?_⟩
      unfold before
      rw [ite_eq_left xm,ite_eq_left ym,ite_eq_right (Nat.lt_asymm zm)]
    have ym := Nat.lt_of_not_le yr
    have zm := Nat.lt_trans ym yz
    rw [stay ym,stay zm]
    have xm : s.x < r+1 := Nat.lt_succ_of_le xr
    refine ⟨Nat.ne_of_gt xm,Nat.ne_of_lt ym,Nat.ne_of_lt zm,?_⟩
    unfold before
    rw [ite_eq_left xm,ite_eq_right (Nat.lt_asymm ym),ite_eq_right (Nat.lt_asymm zm)]
  have xm := Nat.lt_of_not_le xr
  have ym := Nat.lt_trans xm xy
  have zm := Nat.lt_trans ym yz
  rw [stay xm,stay ym,stay zm]
  refine ⟨Nat.ne_of_lt xm,Nat.ne_of_lt ym,Nat.ne_of_lt zm,?_⟩
  unfold before
  rw [ite_eq_right (Nat.lt_asymm xm),ite_eq_right (Nat.lt_asymm ym),ite_eq_right (Nat.lt_asymm zm)]
  rfl

theorem insertBounds (x r : Nat) : r ≤ insertHole x r ∧ insertHole x r ≤ r+1 := by
  unfold insertHole; split
  · exact ⟨Nat.le_succ _,Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _,Nat.le_succ _⟩

theorem maximumBounds (s : Arcs) (n r : Nat) (hr : 0 < r) (hu : r+3 ≤ n) :
    0 < maximumAt s r ∧ maximumAt s r ≤ n := by
  have a := insertBounds s.x r
  have b := insertBounds s.y (insertHole s.x r)
  have c := insertBounds s.z (insertHole s.y (insertHole s.x r))
  exact ⟨Nat.lt_of_lt_of_le hr (Nat.le_trans a.1 (Nat.le_trans b.1 c.1)),
    Nat.le_trans (Nat.le_trans c.2 (Nat.succ_le_succ
      (Nat.le_trans b.2 (Nat.succ_le_succ a.2)))) hu⟩

#print axioms minimumRanks
#print axioms maximumRank
#print axioms maximumBounds
end WidthFour
