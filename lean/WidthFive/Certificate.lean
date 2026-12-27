import WidthFive.Arithmetic
namespace WidthFive.Cert

theorem addmul (n m k : Nat) : (n+m)*k=n*k+m*k := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm k n,Nat.mul_comm k m]

theorem mulmul (n m k : Nat) : n*(m*k)=(n*m)*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Nat.mul_add,ih,Nat.mul_succ]

def col (k x t : Nat) := k*x+t

theorem atVar (x : Nat) : x = col 1 x 0 := (Nat.one_mul x).symm
theorem atConst (k : Nat) : k = k := rfl
theorem addEq {a b x y : Nat} (p : a=x) (q : b=y) : a+b=x+y := by rw [p,q]
theorem cat {a b x y z : Nat} (p : a=x) (q : b=y) (h : x+y=z) : a+b=z := by
  rw [p,q,h]
theorem left {a b x k t : Nat} (h : a+b=t) :
    col k x a+b=col k x t := (Nat.add_assoc _ _ _).trans (congrArg (_ + ·) h)
theorem right {a b x k t : Nat} (h : a+b=t) :
    a+col k x b=col k x t := (Nat.add_left_comm _ _ _).trans (congrArg (_ + ·) h)
theorem both {a b x k j t : Nat} (h : a+b=t) :
    col k x a+col j x b=col (k+j) x t := by
  unfold col
  rw [addmul,← h,Nat.add_assoc,Nat.add_left_comm a,Nat.add_assoc (k*x)]
theorem scale (k : Nat) {a x t : Nat} (p : a=x) (h : k*x=t) : k*a=t := by rw [p,h]
theorem times {k j x a t : Nat} (h : k*a=t) : k*col j x a=col (k*j) x t := by
  unfold col
  rw [Nat.mul_add,mulmul,h]
theorem oppose {x y t : Nat} (h : x ≤ y) (d : Nat) (p : x=t) (q : y+(d+1)=t) : False := by
  have e := (p.trans q.symm)
  rw [e] at h
  exact Nat.not_succ_le_self y (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right y d)) h)
theorem contra {a b : Nat} (k : b+1 ≤ a → False) : a ≤ b := Nat.le_of_not_lt k
theorem eqL {a b : Nat} (h : a=b) : a ≤ b := Nat.le_of_eq h
theorem eqR {a b : Nat} (h : a=b) : b ≤ a := Nat.le_of_eq h.symm
theorem noLe {a b : Nat} (h : b+1 ≤ a) : ¬a ≤ b := Nat.not_le_of_lt h
theorem ltLe (a b : Nat) : a ≤ b ∨ b+1 ≤ a := by
  by_cases h : a ≤ b
  · exact .inl h
  · exact .inr (Nat.lt_of_not_le h)
theorem altLe {P : Prop} (a b : Nat) (l : a ≤ b → P) (r : b+1 ≤ a → P) : P :=
  (ltLe a b).elim l r
theorem ifL {α : Type} {p : Prop} [Decidable p] {x y t : α}
    (h : p) (e : x=t) : (if p then x else y) = t := (ite_eq_left h).trans e
theorem ifR {α : Type} {p : Prop} [Decidable p] {x y t : α}
    (h : ¬p) (e : y=t) : (if p then x else y) = t := (ite_eq_right h).trans e
theorem negA {p q : Prop} (h : ¬p) : ¬ (p ∧ q) := fun c => h c.1
theorem negB {p q : Prop} (h : ¬q) : ¬ (p ∧ q) := fun c => h c.2
theorem negD {p q : Prop} (h : ¬p) (k : ¬q) : ¬ (p ∨ q) := fun c => c.elim h k
theorem subCase (x y : Nat) : y + (x-y) = x ∨ x-y = 0 :=
  (Nat.le_total y x).elim (fun h => .inl (rejoin h)) (fun h => .inr (sub0 h))
theorem minCase (x y : Nat) : (min x y = x ∧ x ≤ y) ∨ (min x y = y ∧ y ≤ x) :=
  (Nat.le_total x y).elim (fun h => .inl ⟨Nat.min_eq_left h,h⟩) (fun h => .inr ⟨minR h,h⟩)
#print axioms oppose
#print axioms both
#print axioms times
end WidthFive.Cert
