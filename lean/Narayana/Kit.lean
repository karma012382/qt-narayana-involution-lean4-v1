import Narayana.Core

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

variable {A B : Type}

theorem totOff {xs : List A} {f : A → Nat} (h : ∀ x, x ∈ xs → f x = 0) : total xs f = 0 :=
  (totEq xs (g := fun _ => 0) h).trans (totZero xs)

theorem totalBuilt (xs : List A) : Built (total xs) := by
  induction xs with
  | nil => exact Built.empty
  | cons a xs ih => exact Built.plus (Built.point a) ih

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

theorem mapLength (xs : List A) (f : A → B) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg Nat.succ ih

theorem mapmap {C : Type} (xs : List A) (f : A → B) (g : B → C) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons _) ih

theorem memMap {x : B} {xs : List A} {f : A → B} :
    x ∈ xs.map f ↔ ∃ a, a ∈ xs ∧ f a = x := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons a xs ih =>
    change x ∈ f a::xs.map f ↔ _
    constructor
    · intro h
      cases mcons h with
      | inl e => exact ⟨a,.head _,e.symm⟩
      | inr e =>
        obtain ⟨b,m,t⟩ := ih.mp e
        exact ⟨b,.tail _ m,t⟩
    · rintro ⟨b,m,t⟩
      cases mcons m with
      | inl e => cases e; cases t; exact .head _
      | inr e => exact .tail _ (ih.mpr ⟨_,e,t⟩)

theorem mapEq (xs : List A) {f g : A → B}
    (e : ∀ i, i ∈ xs → f i = g i) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x::xs.map f = g x::xs.map g
    rw [e x (.head _),ih (fun i h => e i (.tail _ h))]

theorem mapUnique {xs : List A} (u : Unique xs) (f : A → B)
    (h : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) : Unique (xs.map f) := by
  induction u with
  | nil => exact .nil
  | @cons x xs n _ ih =>
    refine .cons ?_ (ih (fun a b ha hb => h a b (.tail _ ha) (.tail _ hb)))
    intro m
    obtain ⟨y,my,e⟩ := memMap.mp m
    exact n (h y x (.tail _ my) (.head _) e ▸ my)

theorem totMap (xs : List A) (f : A → B) (g : B → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (g (f x) + ·) ih

theorem inSeq {i n : Nat} : i ∈ seq n ↔ i < n := by
  induction n generalizing i with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact (Nat.not_succ_le_zero _ h).elim
  | succ n ih =>
    change i ∈ 0::(seq n).map Nat.succ ↔ _
    constructor
    · intro h
      cases mcons h with
      | inl e => cases e; exact Nat.zero_lt_succ _
      | inr e =>
        obtain ⟨j,m,rfl⟩ := memMap.mp e
        exact Nat.succ_lt_succ (ih.mp m)
    · intro h
      cases i with
      | zero => exact .head _
      | succ i => exact .tail _ (memMap.mpr ⟨_,ih.mpr (Nat.le_of_succ_le_succ h),rfl⟩)

theorem seqLen (n : Nat) : (seq n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ((mapLength (seq n) Nat.succ).trans ih)

theorem seqUnique (n : Nat) : Unique (seq n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    refine .cons ?_ (mapUnique ih Nat.succ (fun _ _ _ _ e => Nat.succ.inj e))
    intro m
    obtain ⟨j,_,e⟩ := memMap.mp m
    exact nz j e

def tab (n : Nat) (f : Nat → Nat) : Vec := (seq n).map f

theorem tabRead (n : Nat) (f : Nat → Nat) {i : Nat} (h : i < n) : readV (tab n f) i = f i := by
  induction n generalizing f i with
  | zero => exact (Nat.not_succ_le_zero _ h).elim
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change readV (((seq n).map Nat.succ).map f) i = f (i+1)
      rw [mapmap]
      exact ih (fun x => f x.succ) (Nat.le_of_succ_le_succ h)

theorem readTab (n : Nat) (w : Vec) (e : w.length = n) : tab n (readV w) = w := by
  induction n generalizing w with
  | zero =>
    cases w
    · rfl
    · cases e
  | succ n ih =>
    cases w with
    | nil => cases e
    | cons a w =>
      change a::(((seq n).map Nat.succ).map (readV (a::w))) = _
      rw [mapmap]
      exact congrArg (List.cons a) (ih w (Nat.succ.inj e))

theorem tabEq {n : Nat} {f g : Nat → Nat} (e : ∀ i, i < n → f i = g i) : tab n f = tab n g :=
  mapEq _ (fun i h => e i (inSeq.mp h))
theorem tabFull (n : Nat) (f : Nat → Nat) : (tab n f).length = n :=
  (mapLength (seq n) f).trans (seqLen n)

theorem readMap (d : A) (f : A → Nat) (xs : List A) {i : Nat} (h : i < xs.length) :
    readV (xs.map f) i = f (pick d xs i) := by
  induction xs generalizing i with
  | nil => exact (Nat.not_succ_le_zero _ h).elim
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.le_of_succ_le_succ h)

theorem pickMap (d : A) (e : B) (f : A → B) (xs : List A) {i : Nat} (h : i < xs.length) :
    pick e (xs.map f) i = f (pick d xs i) := by
  induction xs generalizing i with
  | nil => exact (Nat.not_succ_le_zero _ h).elim
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.le_of_succ_le_succ h)

def rank [DecidableEq A] (x : A) (xs : List A) : Nat :=
  xs.foldr (fun a j => if x = a then 0 else j+1) 0

theorem rankPick [DecidableEq A] (d : A) {x : A} {xs : List A} (h : x ∈ xs) :
    rank x xs < xs.length ∧ pick d xs (rank x xs) = x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    have e : rank x (y::ys) = if x = y then 0 else rank x ys + 1 := rfl
    rw [e]
    by_cases k : x = y
    · rw [ite_eq_left k,k]; exact ⟨Nat.zero_lt_succ _,rfl⟩
    · rw [ite_eq_right k]
      have u := ih ((mcons h).resolve_left k)
      exact ⟨Nat.succ_lt_succ u.1,u.2⟩

theorem pickRank [DecidableEq A] (d : A) {xs : List A} (h : Unique xs)
    (n : Nat) (hn : n < xs.length) : pick d xs n ∈ xs ∧ rank (pick d xs n) xs = n := by
  induction h generalizing n with
  | nil => exact (Nat.not_succ_le_zero _ hn).elim
  | @cons x xs h _ ih =>
    cases n with
    | zero =>
      exact ⟨.head _,show (if x = x then 0 else rank x xs + 1) = 0 from ite_eq_left rfl⟩
    | succ n =>
      obtain ⟨m,k⟩ := ih n (Nat.le_of_succ_le_succ hn)
      refine ⟨.tail _ m,?_⟩
      change (if pick d xs n = x then 0 else rank (pick d xs n) xs + 1) = n+1
      rw [ite_eq_right (fun e : pick d xs n = x => h (e ▸ m)),k]

def sift (p : A → Bool) (xs : List A) : List A :=
  xs.foldr (fun x ys => if p x then x::ys else ys) []

theorem siftMem {p : A → Bool} {xs : List A} {x : A} :
    x ∈ sift p xs ↔ x ∈ xs ∧ p x = true := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a xs ih =>
    change x ∈ (if p a then a::sift p xs else sift p xs) ↔ _
    by_cases e : p a = true
    · rw [ite_eq_left e]
      constructor
      · intro h
        cases mcons h with
        | inl h => cases h; exact ⟨.head _,e⟩
        | inr h => exact ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · rintro ⟨h,u⟩
        cases mcons h with
        | inl h => cases h; exact .head _
        | inr h => exact .tail _ (ih.mpr ⟨h,u⟩)
    · rw [ite_eq_right e]
      constructor
      · intro h; exact ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · rintro ⟨h,u⟩
        cases mcons h with
        | inl h => cases h; exact (e u).elim
        | inr h => exact ih.mpr ⟨h,u⟩

theorem siftUnique (p : A → Bool) {xs : List A} (u : Unique xs) : Unique (sift p xs) := by
  induction u with
  | nil => exact .nil
  | @cons x xs h _ ih =>
    change Unique (if p x then x::sift p xs else sift p xs)
    split
    · exact .cons (fun m => h (siftMem.mp m).1) ih
    · exact ih

theorem siftLength (p : A → Bool) (xs : List A) :
    (sift p xs).length = total xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if p a then a::sift p xs else sift p xs).length = _
    rw [tot]
    by_cases h : p a = true
    · rw [ite_eq_left h,ite_eq_left h,List.length_cons,ih,Nat.add_comm]
    · rw [ite_eq_right h,ite_eq_right h,Nat.zero_add,ih]

def has [DecidableEq A] (x : A) (xs : List A) : Bool :=
  xs.foldr (fun y b => if x = y then true else b) false

theorem hasMem [DecidableEq A] {x : A} {xs : List A} : has x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons y ys ih =>
    change (if x = y then true else has x ys) = true ↔ _
    by_cases e : x = y
    · rw [ite_eq_left e]; exact ⟨fun _ => e ▸ .head _,fun _ => rfl⟩
    · rw [ite_eq_right e]
      exact ⟨fun h => .tail _ (ih.mp h),fun h => ih.mpr ((mcons h).resolve_left e)⟩

theorem memOr [DecidableEq A] (x : A) (xs : List A) : x ∈ xs ∨ (x ∈ xs → False) := by
  cases h : has x xs with
  | true => exact .inl (hasMem.mp h)
  | false => exact .inr (fun m => by rw [hasMem.mpr m] at h; cases h)

theorem allTrue {p : A → Bool} {xs : List A} (h : ∀ x, x ∈ xs → p x = true) : every xs p = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (p x && every xs p) = true
    rw [h x (.head _),ih (fun y m => h y (.tail _ m))]; rfl

theorem bindLen (xs : List A) (f : A → List B) (c : Nat)
    (h : ∀ x, (f x).length = c) : (bindL xs f).length = xs.length * c := by
  rw [← totOne,totBind]
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    rw [tot,ih,totOne,h,List.length_cons,Nat.succ_mul,Nat.add_comm]

#print axioms reindex
#print axioms siftUnique
#print axioms bindLen
#print axioms pickRank
#print axioms memOr
#print axioms readMap
end Narayana
