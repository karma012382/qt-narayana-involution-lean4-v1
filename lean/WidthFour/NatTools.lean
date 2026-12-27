import WidthFour.Model
namespace WidthFour

theorem drop (a b : Nat) : a+b-a = b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

theorem dropR (a b : Nat) : a+b-b = a := by rw [Nat.add_comm, drop]

theorem rejoin {a b : Nat} (h : a ≤ b) : a+(b-a) = b := by
  obtain ⟨t, ht⟩ := Nat.le.dest h
  rw [← ht, drop]

theorem rejoinR {a b : Nat} (h : a ≤ b) : b-a+a = b :=
  (Nat.add_comm _ _).trans (rejoin h)

theorem dropBoth (a b c : Nat) : (a+b) - (a+c) = b-c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add]
  | succ a ih => rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ, ih]

theorem dropBothR (a b c : Nat) : (a+c) - (b+c) = a-b := by
  rw [Nat.add_comm a, Nat.add_comm b, dropBoth]

theorem cancel {x y a : Nat} (e : x+a = y+a) : x = y := by
  exact (dropR x a).symm.trans ((congrArg (fun b => b-a) e).trans (dropR y a))

theorem nz (x : Nat) : x+1 ≠ 0 := fun h => Nat.not_succ_le_zero x (Nat.le_of_eq h)
theorem notSame (x : Nat) : x+1 ≠ x := fun h => Nat.lt_irrefl x (Nat.le_of_eq h)
theorem split2 (x : Nat) : ∃ m, x = m+m ∨ x = m+m+1 := by
  induction x with
  | zero => exact ⟨0,.inl rfl⟩
  | succ x ih =>
    obtain ⟨m, hm⟩ := ih
    cases hm with
    | inl h => exact ⟨m,.inr (congrArg Nat.succ h)⟩
    | inr h =>
      refine ⟨m+1,.inl ?_⟩
      rw [h, Nat.succ_add m m.succ]
      rfl

theorem halvesEven (m : Nat) : halves (m+m) = (m,m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.succ_add]
    change ((halves (m+m)).1+1,(halves (m+m)).2+1) = _
    rw [ih]

theorem halvesOdd (m : Nat) : halves (m+m+1) = (m,m+1) := by
  change ((halves (m+m)).2,(halves (m+m)).1+1) = _
  rw [halvesEven]

theorem minL (a t : Nat) : min a (a+t) = a := Nat.min_eq_left (Nat.le_add_right _ _)
theorem minR (a t : Nat) : min (a+t) a = a := by
  rw [Nat.min_def]
  split
  · exact Nat.le_antisymm ‹_› (Nat.le_add_right _ _)
  · rfl

theorem minZeroL (a : Nat) : min 0 a = 0 := Nat.min_eq_left (Nat.zero_le a)

#print axioms drop
#print axioms halvesEven
#print axioms split2
end WidthFour
