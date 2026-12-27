import WidthFour.Bounds
namespace WidthFour
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

abbrev Fold (A : Type) := (A → Nat) → Nat

inductive Built {A : Type} : Fold A → Prop where
  | empty : Built (fun _ => 0)
  | point (x : A) : Built (fun f => f x)
  | plus {s t : Fold A} : Built s → Built t → Built (fun f => s f + t f)

theorem pairCongr {x y a b : Nat} (h : x=y) (k : a=b) : x+a = y+b := by rw [h,k]

variable {A B : Type} {s : Fold A} {t : Fold B}

theorem Built.congr (hs : Built s) {f g : A → Nat} (e : ∀ x, f x = g x) : s f = s g := by
  induction hs with
  | empty => rfl
  | point x => exact e x
  | plus _ _ i j => exact pairCongr i j

theorem Built.zero (hs : Built s) : s (fun _ => 0) = 0 := by
  induction hs with
  | empty | point => rfl
  | plus _ _ i j => exact pairCongr i j

theorem Built.add (hs : Built s) (f g : A → Nat) :
    s (fun x => f x + g x) = s f + s g := by
  induction hs with
  | empty | point => rfl
  | @plus a b _ _ i j =>
    dsimp only
    rw [i,j,Nat.add_assoc,Nat.add_assoc,Nat.add_left_comm (a g) (b f)]

theorem Built.commute (hs : Built s) (ht : Built t) (f : A → B → Nat) :
    s (fun x => t (f x)) = t (fun y => s (fun x => f x y)) := by
  induction hs with
  | empty => exact ht.zero.symm
  | point => rfl
  | @plus a b _ _ i j =>
    exact (pairCongr i j).trans
      (ht.add (fun y => a (fun x => f x y)) (fun y => b (fun x => f x y))).symm

def Focus (s : Fold A) (a : A) :=
  ∀ f : A → Nat, (∀ b, b ≠ a → f b = 0) → s f = f a

theorem Built.reindex (hs : Built s) (all : ∀ a, Focus s a)
    (T : A → A) (inv : ∀ a, T (T a) = a)
    (test : A → A → Bool) (hit : ∀ a, test a a = true)
    (sound : ∀ x y, test x y = true → x = y)
    (f g : A → Nat) (e : ∀ x, f x = g (T x)) : s f = s g := by
  let mat := fun x y => if test (T x) y then f x else 0
  calc
    s f = s (fun x => s (mat x)) := by
      apply hs.congr
      intro x
      have h := all (T x) (mat x) (by
        intro y hy
        exact ite_eq_right (fun t => hy (sound _ _ t).symm))
      exact (h.trans (ite_eq_left (hit _))).symm
    _ = s (fun y => s (fun x => mat x y)) := hs.commute hs mat
    _ = s g := by
      apply hs.congr
      intro y
      have h := all (T y) (fun x => mat x y) (by
        intro x hx
        apply ite_eq_right
        intro t
        exact hx ((inv x).symm.trans (congrArg T (sound _ _ t))))
      dsimp only [mat] at h
      rw [h,inv,ite_eq_left (hit _),e,inv]

theorem buildThrough (n : Nat) (u : Nat → Fold A) (h : ∀ i, Built (u i)) :
    Built (fun f => through n (fun i => u i f)) := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact Built.plus ih (h (n+1))

theorem throughZero (n : Nat) (f : Nat → Nat) (h : ∀ i, i ≤ n → f i = 0) :
    through n f = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    change through n f + f (n+1) = 0
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)),h _ (Nat.le_refl _)]

theorem throughOff (n : Nat) (f : Nat → Nat) (h : ∀ i, f i = 0) :
    through n f = 0 := throughZero _ _ (fun i _ => h i)

theorem throughFocus {n i : Nat} (hi : i ≤ n) : Focus (through n) i := by
  intro f h
  induction n with
  | zero =>
    have e := Nat.le_antisymm hi (Nat.zero_le i)
    rw [e]; rfl
  | succ n ih =>
    change through n f + f (n+1) = f i
    cases Nat.eq_or_lt_of_le hi with
    | inl e =>
      have z := throughZero n f (fun j hj => h j (fun t =>
        (Nat.not_le_of_lt (Nat.lt_succ_self n)) (Nat.le_trans (Nat.le_of_eq (t.trans e).symm) hj)))
      rw [z,Nat.zero_add,e]
    | inr e =>
      rw [h _ (fun t => Nat.ne_of_lt e t.symm),ih (Nat.le_of_lt_succ e),Nat.add_zero]

#print axioms Built.reindex
#print axioms throughFocus
end WidthFour
