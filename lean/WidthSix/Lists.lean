import WidthSix.Toggle
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {A B : Type}

def total (xs : List A) (f : A → Nat) : Nat := xs.foldr (fun a b => f a + b) 0
def bindL (xs : List A) (f : A → List B) := xs.foldr (fun a b => f a ++ b) []
def every (xs : List A) (p : A → Bool) := xs.foldr (fun x b => p x && b) true

theorem tot (x : A) (xs : List A) (f : A → Nat) :
    total (x::xs) f = f x + total xs f := rfl

theorem totEq (xs : List A) {f g : A → Nat} (h : ∀ x, x ∈ xs → f x = g x) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tot, tot, h x (.head _), ih (fun y hy => h y (.tail _ hy))]

theorem totPlus (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tot,tot,tot,ih,Nat.add_assoc,Nat.add_left_comm (g x),Nat.add_assoc]

theorem totZero (xs : List A) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [tot,ih]

theorem totScale (xs : List A) (c : Nat) (f : A → Nat) :
    total xs (fun x => c*f x) = c*total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [tot,tot,ih,Nat.mul_add]

theorem totOne (xs : List A) : total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [tot,ih,Nat.add_comm]; rfl

theorem totCat (xs ys : List A) (f : A → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change f x + total (xs ++ ys) f = (f x + total xs f) + total ys f
    rw [ih,Nat.add_assoc]

theorem totBind (xs : List A) (f : A → List B) (g : B → Nat) :
    total (bindL xs f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total (f x ++ bindL xs f) g = _
    rw [totCat,ih]; rfl

theorem mcons {x y : A} {xs : List A} (h : x ∈ y::xs) : x = y ∨ x ∈ xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem eAll {p : A → Bool} {xs : List A} (h : every xs p = true)
    {x : A} (hx : x ∈ xs) : p x = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    change (p y && every ys p) = true at h
    cases ep : p y with
    | false => rw [ep] at h; cases h
    | true =>
      rw [ep] at h
      cases mcons hx with
      | inl e => exact e.symm ▸ ep
      | inr m => exact ih h m

theorem mcat {x : A} {xs ys : List A} : x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil =>
    constructor
    · exact fun h => .inr h
    · intro h; cases h with
      | inl e => cases e
      | inr e => exact e
  | cons y ys' ih =>
    constructor
    · intro h
      cases mcons (show x ∈ y::(ys' ++ ys) from h) with
      | inl e => cases e; exact .inl (.head _)
      | inr h =>
        cases ih.mp h with
        | inl m => exact .inl (.tail _ m)
        | inr m => exact .inr m
    · intro h
      change x ∈ y::(ys' ++ ys)
      cases h with
      | inl e =>
        cases mcons e with
        | inl e => cases e; exact .head _
        | inr e => exact .tail _ (ih.mpr (.inl e))
      | inr e => exact .tail _ (ih.mpr (.inr e))

theorem mbind {xs : List A} {f : A → List B} {b : B} :
    b ∈ bindL xs f ↔ ∃ x, x ∈ xs ∧ b ∈ f x := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons x xs ih =>
    change b ∈ f x ++ bindL xs f ↔ _
    constructor
    · intro h
      cases mcat.mp h with
      | inl e => exact ⟨x,.head _,e⟩
      | inr e =>
        obtain ⟨y,hy,m⟩ := ih.mp e
        exact ⟨y,.tail _ hy,m⟩
    · rintro ⟨y,hy,m⟩
      apply mcat.mpr
      cases mcons hy with
      | inl e => cases e; exact .inl m
      | inr e => exact .inr (ih.mpr ⟨_,e,m⟩)

inductive Unique : List A → Prop where
  | nil : Unique []
  | cons {x : A} {xs : List A} : (x ∈ xs → False) → Unique xs → Unique (x::xs)

theorem ucat {xs ys : List A} (hx : Unique xs) (hy : Unique ys)
    (h : ∀ x, x ∈ xs → x ∈ ys → False) : Unique (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | @cons x xs hx _ ih =>
    exact .cons (fun he => (mcat.mp he).elim hx (h x (.head _)))
      (ih (fun z hz => h z (.tail _ hz)))

theorem ubind {xs : List A} {f : A → List B} (u : Unique xs)
    (v : ∀ x, Unique (f x))
    (h : ∀ x y b, b ∈ f x → b ∈ f y → x = y) : Unique (bindL xs f) := by
  induction u with
  | nil => exact .nil
  | @cons x xs hx _ ih =>
    apply ucat (v x) ih
    intro b hb he
    obtain ⟨y,hy,m⟩ := mbind.mp he
    exact hx ((h x y b hb m).symm ▸ hy)

def uniq [DecidableEq A] (xs : List A) :=
  xs.foldr (fun x (z : List A × Bool) =>
    (x::z.1, every z.1 (fun a => decide (x ≠ a)) && z.2)) ([],true)

theorem uniqOK [DecidableEq A] (xs : List A) :
    (uniq xs).1 = xs ∧ ((uniq xs).2 = true → Unique xs) := by
  induction xs with
  | nil => exact ⟨rfl,fun _ => .nil⟩
  | cons x xs ih =>
    refine ⟨congrArg (List.cons x) ih.1, ?_⟩
    change (every (uniq xs).1 (fun a => decide (x ≠ a)) && (uniq xs).2) = true → _
    rw [ih.1]
    intro h
    cases e : every xs (fun a => decide (x ≠ a)) with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      exact .cons (fun hx => of_decide_eq_true (eAll e hx) rfl) (ih.2 h)

theorem msing {x y : A} (h : x ∈ [y]) : x = y :=
  (mcons h).elim id (fun e => by cases e)

#print axioms uniqOK
#print axioms ubind
#print axioms totBind
end WidthSix
