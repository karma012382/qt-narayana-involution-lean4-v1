import WidthFive.Model
namespace WidthFive
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

theorem drop (a b : Nat) : a+b-a = b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

theorem rejoin {a b : Nat} (h : a ≤ b) : a+(b-a) = b := by
  obtain ⟨t, ht⟩ := Nat.le.dest h
  rw [← ht, drop]

theorem sub0 {a b : Nat} (h : b ≤ a) : b-a = 0 := by
  obtain ⟨t, ht⟩ := Nat.le.dest h
  rw [← ht]
  clear h ht
  induction b with
  | zero => exact Nat.zero_sub _
  | succ b ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

theorem goQR (k : Nat) (hk : 0 < k) (fuel x : Nat) (hx : x < fuel) :
    k * Nat.div.go k hk fuel x hx + Nat.modCore.go k hk fuel x hx = x := by
  induction fuel generalizing x with
  | zero => exact (Nat.not_succ_le_zero _ hx).elim
  | succ fuel ih =>
    rw [Nat.div.go.eq_1,Nat.modCore.go.eq_1]
    by_cases h : k ≤ x
    · rw [dite_eq_left h, dite_eq_left h,Nat.mul_succ,Nat.add_comm _ k,Nat.add_assoc,ih,rejoin h]
    · rw [dite_eq_right h,dite_eq_right h,Nat.mul_zero,Nat.zero_add]

theorem qr (k x : Nat) (hk : 0 < k) : k*(x/k) + x%k = x := by
  have h : k*(x/k) + Nat.modCore x k = x := by
    change k * Nat.div x k + _ = _
    rw [Nat.div.eq_def,Nat.modCore.eq_def,dite_eq_left hk,dite_eq_left hk]
    exact goQR k hk (x+1) x (Nat.le_refl _)
  have e : x%k = Nat.modCore x k := by
    change Nat.mod x k = _
    cases x with
    | zero =>
      rw [Nat.modCore.eq_def,dite_eq_left hk,Nat.modCore.go.eq_1,dite_eq_right (Nat.not_le_of_lt hk)]
      rfl
    | succ x =>
      rw [Nat.mod.eq_def]
      dsimp only
      by_cases hkx : k ≤ x+1
      · rw [ite_eq_left hkx]
      · rw [ite_eq_right hkx,Nat.modCore.eq_def,dite_eq_left hk,Nat.modCore.go.eq_1,dite_eq_right hkx]
  rw [e,h]

theorem minR {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  split
  · exact Nat.le_antisymm ‹_› h
  · rfl

theorem div2 (x : Nat) : 2*(x/2) + x%2 = x := qr 2 x (by decide)
theorem div3 (x : Nat) : 3*(x/3) + x%3 = x := qr 3 x (by decide)
theorem rem2 (x : Nat) : x%2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt x (by decide : 0 < 2))
theorem rem3 (x : Nat) : x%3 ≤ 2 := Nat.le_of_lt_succ (Nat.mod_lt x (by decide : 0 < 3))

#print axioms sub0
#print axioms div2
#print axioms div3
#print axioms qr
end WidthFive
