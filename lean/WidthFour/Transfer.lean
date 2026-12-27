import WidthFour.Weights
namespace WidthFour
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

theorem minX (x y : Nat) : min x y ≤ x := by
  rw [Nat.min_def]; split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_ge ‹_›

theorem minY (x y : Nat) : min x y ≤ y := by
  rw [Nat.min_def]; split
  · assumption
  · exact Nat.le_refl _

theorem Free.shift {x y : Nat} (h : Free x y) (m : Nat) : min (x+m) (y+m) = m := by
  cases h with
  | inl hx => rw [hx,Nat.zero_add,Nat.add_comm y,minL]
  | inr hy => rw [hy,Nat.zero_add,Nat.add_comm x,minR]

theorem residue (x y : Nat) : Free (x-min x y) (y-min x y) := by
  rw [Nat.min_def]; split
  · exact .inl (Nat.sub_self _)
  · exact .inr (Nat.sub_self _)

theorem addNZ {x : Nat} (h : x ≠ 0) (y : Nat) : x+y ≠ 0 := by
  intro e
  exact h (Nat.le_antisymm (Nat.le_trans (Nat.le_add_right x y) (Nat.le_of_eq e)) (Nat.zero_le _))

theorem dist1 {x : Nat} (h : x ≠ 0) (m : Nat) : x+m-1 = (x-1)+m := by
  cases x with
  | zero => exact False.elim (h rfl)
  | succ x => rw [Nat.succ_add]; rfl

theorem protect {x m : Nat} (h : x ≠ 0) (hm : m ≤ x-1) :
    x-m ≠ 0 ∧ (x-m)-1 = (x-1)-m := by
  have l : 1 ≤ x := by cases x with
    | zero => exact False.elim (h rfl)
    | succ t => exact Nat.succ_le_succ (Nat.zero_le _)
  have eq : x-m = ((x-1)-m)+1 := by
    apply diff
    rw [← Nat.add_assoc, rejoin hm, rejoinR l]
  rw [eq]
  exact ⟨nz _,rfl⟩

theorem weight4 (l : Bag) : Weight (move4 l) l := by
  unfold move4; split
  · exact reflWeight _
  · have v := rejoinR (minX l.v l.w)
    have w := rejoinR (minY l.v l.w)
    generalize min l.v l.w = m at v w ⊢
    refine ⟨?_,?_,?_⟩ <;> dsimp only [mass,wtQ,wtT] <;>
      conv => rhs; rw [← v,← w]
    all_goals simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl

theorem weightR (l : Bag) : Weight (moveR l) l := by
  have v := rejoinR (minX l.v l.w)
  have w := rejoinR (minY l.v l.w)
  unfold moveR
  generalize min l.v l.w = m at v w ⊢
  refine ⟨?_,?_,?_⟩ <;> dsimp only [mass,wtQ,wtT] <;>
    conv => rhs; rw [← v,← w]
  all_goals simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl

theorem weightL (l : Bag) : Weight (moveL l) l := (weightR (reflect l)).flip

theorem undoMove4 (l : Bag) (h : Initial l) : undo4 (move4 l) = l := by
  unfold move4
  by_cases u : l.u = 0
  · rw [ite_eq_left u]; unfold undo4; rw [ite_eq_left u]
  rw [ite_eq_right u]
  dsimp only [undo4]
  rw [ite_eq_right (addNZ u _),dist1 u,h.2.2.shift,dropR,dropR,
      rejoinR (minX _ _),rejoinR (minY _ _)]

theorem moveUndo4 (l : Bag) (h : Middle l) : move4 (undo4 l) = l := by
  unfold undo4
  by_cases u : l.u = 0
  · rw [ite_eq_left u]; unfold move4; rw [ite_eq_left u]
  rw [ite_eq_right u]
  dsimp only [move4]
  have hv : Free l.v l.w := h.2.2.elim (fun e => False.elim (u e)) id
  rw [ite_eq_right (protect u (minY l.c _)).1,hv.shift,dropR,dropR,
      rejoinR (minX _ _),rejoinR (Nat.le_trans (minY _ _) (by
        cases eq : l.u with
        | zero => exact False.elim (u eq)
        | succ x => exact Nat.le_succ _))]

theorem mid4 (l : Bag) (h : Initial l) : Middle (move4 l) := by
  unfold move4
  by_cases u : l.u = 0
  · rw [ite_eq_left u]
    exact ⟨h.1,h.2.1,.inl u⟩
  rw [ite_eq_right u]
  have d := h.1.2.1.left u
  by_cases f : l.f = 0
  · exact ⟨⟨.inl d,.inl d,.inl f⟩,⟨.inl d,.inl f⟩,.inr (residue _ _)⟩
  have v := h.1.2.2.right f
  have m : min l.v l.w = 0 := by rw [v,minZeroL]
  dsimp only
  rw [m]
  exact ⟨h.1,h.2.1,.inr (.inl v)⟩

theorem init4 (l : Bag) (h : Middle l) : Initial (undo4 l) := by
  unfold undo4
  by_cases u : l.u = 0
  · rw [ite_eq_left u]
    exact ⟨h.1,h.2.1,.inr (by rw [u])⟩
  rw [ite_eq_right u]
  have d := h.1.2.1.left u
  by_cases f : l.f = 0
  · refine ⟨⟨.inl d,.inl d,.inl f⟩,⟨.inl d,.inl f⟩,?_⟩
    dsimp only
    rw [(protect u (minY l.c _)).2]
    exact residue _ _
  have c := h.2.1.2.right f
  have m : min l.c (l.u-1) = 0 := by rw [c,minZeroL]
  dsimp only
  rw [m]
  exact ⟨h.1,h.2.1,.inl c⟩

#print axioms weight4
#print axioms weightR
#print axioms undoMove4
#print axioms moveUndo4
#print axioms mid4
#print axioms init4
end WidthFour
