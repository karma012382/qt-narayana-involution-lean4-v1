import WidthSix.Mate
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open WidthFour
variable {A : Type}

theorem totalBuilt (xs : List A) : Built (total xs) := by
  induction xs with
  | nil => exact Built.empty
  | cons a xs ih => exact Built.plus (Built.point a) ih

theorem totOff {xs : List A} {f : A → Nat} (h : ∀ x, x ∈ xs → f x = 0) : total xs f = 0 :=
  (totEq xs (g := fun _ => 0) h).trans (totZero xs)

theorem focus {xs : List A} (u : Unique xs) {x : A} (m : x ∈ xs) (f : A → Nat)
    (h : ∀ y, y ∈ xs → y ≠ x → f y = 0) : total xs f = f x := by
  induction u with
  | nil => cases m
  | @cons y ys n _ ih =>
    rw [tot]
    cases mcons m with
    | inl e =>
      cases e
      rw [totOff (xs := ys) (f := f) (fun z hz =>
        h z (.tail _ hz) (fun t => n (t ▸ hz)))]
      rfl
    | inr e =>
      rw [h y (.head _) (fun t => n (t.symm ▸ e)),Nat.zero_add]
      exact ih e (fun z hz => h z (.tail _ hz))

theorem reindex [DecidableEq A] {xs : List A} (u : Unique xs) (T : A → A)
    (ok : ∀ x, x ∈ xs → T x ∈ xs ∧ T (T x) = x)
    (f g : A → Nat) (e : ∀ x, x ∈ xs → f x = g (T x)) : total xs f = total xs g := by
  let mat := fun x y => if T x = y then f x else 0
  calc
    total xs f = total xs (fun x => total xs (mat x)) := by
      apply totEq
      intro x hx
      have a := focus u (ok x hx).1 (mat x) (fun _ _ h => ite_eq_right (Ne.symm h))
      exact (a.trans (ite_eq_left rfl)).symm
    _ = total xs (fun y => total xs (fun x => mat x y)) :=
      (totalBuilt xs).commute (totalBuilt xs) mat
    _ = total xs g := by
      apply totEq
      intro y hy
      have h := focus u (ok y hy).1 (fun x => mat x y) (by
        intro x hx ne
        exact ite_eq_right (fun t : T x = y => ne ((ok x hx).2.symm.trans (congrArg T t))))
      dsimp only [mat] at h
      rw [h,ite_eq_left (ok y hy).2,e _ (ok y hy).1,(ok y hy).2]

theorem contained {xs : List A} {x : A} (h : x ∈ xs) (f : A → Nat) : f x ≤ total xs f := by
  induction h with
  | head _ => exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem mapLength {B : Type} (xs : List A) (f : A → B) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg Nat.succ ih

#print axioms reindex
#print axioms focus
end WidthSix
