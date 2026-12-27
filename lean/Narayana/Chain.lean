import Narayana.Mate

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def vectors (k m : Nat) : List Vec :=
  Nat.rec [[]] (fun _ vs => bindL (seq (m+1)) (fun a => vs.map (List.cons a))) k
def pool (T : Table) (m : Nat) : List State :=
  bindL (atoms T) fun x => (vectors T.size m).map (State.mk x)

def termCount (T : Table) : Nat := total T.lines (fun r => 2 ^ r.extra.length)

def bound (T : Table) (m : Nat) : Nat := termCount T * (m+1)^T.size

theorem bound_uniform {T : Table} {h : Nat} (u : ∀ r, r ∈ T.lines → r.extra.length = h) (m : Nat) :
    bound T m = T.lines.length * 2^h * (m+1)^T.size := by
  have e : termCount T = T.lines.length * 2^h := by
    unfold termCount
    generalize T.lines = xs at u
    induction xs with
    | nil => exact (Nat.zero_mul _).symm
    | cons x xs ih =>
      rw [tot,ih (fun r m => u r (.tail _ m)),u x (.head _),List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [bound,e]

theorem atomsLen (T : Table) : (atoms T).length = termCount T := by
  rw [← totOne,atoms,totBind]
  apply totEq
  intro r _
  rw [totOne,block,mapLength,masksLen]

theorem vectorsIn {v : Vec} {m : Nat} (h : ∀ j, j < v.length → readV v j ≤ m) :
    v ∈ vectors v.length m := by
  induction v with
  | nil => exact .head _
  | cons x xs ih =>
    change x::xs ∈ bindL (seq (m+1)) (fun a => (vectors xs.length m).map (List.cons a))
    exact mbind.mpr ⟨x,inSeq.mpr (Nat.succ_le_succ (h 0 (Nat.zero_lt_succ _))),
      memMap.mpr ⟨xs,ih (fun j hj => h (j+1) (Nat.succ_lt_succ hj)),rfl⟩⟩

theorem vecLen (k m : Nat) : (vectors k m).length = (m+1)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (bindL (seq (m+1)) (fun a => (vectors k m).map (List.cons a))).length = _
    rw [bindLen _ _ ((m+1)^k) (fun a => (mapLength _ _).trans ih),seqLen,Nat.pow_succ,Nat.mul_comm]

theorem poolLen (T : Table) (m : Nat) : (pool T m).length = bound T m := by
  rw [pool,bindLen _ _ ((m+1)^T.size) (fun a => (mapLength _ _).trans (vecLen _ _)),atomsLen]; rfl

variable {T : Table}

theorem stateIn {z : State} (h : OK T z) : z ∈ pool T (score T z).d := by
  refine mbind.mpr ⟨z.x,inAtoms.mpr h.1,memMap.mpr ⟨z.v,?_,rfl⟩⟩
  have l : z.v.length = T.size := h.2.1
  rw [← l]
  apply vectorsIn
  intro j hj
  rw [l] at hj
  have e : readV z.v j ≤ total T.ix (readV z.v) := contained (ixIn.mpr hj) _
  exact Nat.le_trans e (Nat.le_add_left _ _)

section cut
variable {A : Type} [DecidableEq A]
def cutOut (a : A) (xs : List A) : List A :=
  xs.foldr (fun b ys => if a = b then ys else b::ys) []

theorem cutMem {a b : A} {xs : List A} (m : b ∈ xs) (n : a ≠ b) : b ∈ cutOut a xs := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    change b ∈ (if a = x then cutOut a xs else x::cutOut a xs)
    by_cases e : a = x
    · rw [ite_eq_left e]; exact ih ((mcons m).resolve_left (fun t => n (e.trans t.symm)))
    · rw [ite_eq_right e]
      cases mcons m with
      | inl t => cases t; exact .head _
      | inr t => exact .tail _ (ih t)

theorem cutLen (a : A) (xs : List A) :
    (cutOut a xs).length ≤ xs.length ∧ (a ∈ xs → (cutOut a xs).length < xs.length) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,fun m => by cases m⟩
  | cons x xs ih =>
    change (if a = x then cutOut a xs else x::cutOut a xs).length ≤ xs.length+1 ∧
      (_ → (if a = x then cutOut a xs else x::cutOut a xs).length < xs.length+1)
    by_cases e : a = x
    · rw [ite_eq_left e]; exact ⟨Nat.le_succ_of_le ih.1, fun _ => Nat.succ_le_succ ih.1⟩
    · rw [ite_eq_right e]
      exact ⟨Nat.succ_le_succ ih.1,fun m => Nat.succ_lt_succ (ih.2 ((mcons m).resolve_left e))⟩
end cut

def step (T : Table) (x : State) : State := tog (M T x)

theorem step_perm (hT : Valid T) (hb : Balanced T) {z : State} (h : OK T z) :
    M T (tog (step T z)) = z ∧ step T (M T (tog z)) = z ∧ step T (tog (step T z)) = tog z := by
  have a : M T (tog (step T z)) = z := by rw [step,tog_tog,M_twice hT hb h]
  refine ⟨a,?_,?_⟩
  · rw [step,M_twice hT hb (tog_ok hT h),tog_tog]
  · rw [step,a]

inductive Chain (T : Table) : Nat → State → State → Prop where
  | zero {x : State} : OK T x → Chain T 0 x x
  | cons {x y : State} {k : Nat} :
      OK T x → rest (M T x) = false → Chain T k (step T x) y → Chain T (k+1) x y

variable {x y z : State} {k l : Nat}

theorem Chain.left (c : Chain T k x y) : OK T x := by
  cases c with
  | zero h | cons h _ _ => exact h
theorem Chain.right (c : Chain T k x y) : OK T y := by
  induction c with
  | zero h => exact h
  | cons _ _ _ ih => exact ih

theorem Chain.append (hT : Valid T) (hb : Balanced T) (c : Chain T k x y)
    (h : rest (M T y) = false) : Chain T (k+1) x (step T y) := by
  induction c with
  | zero u => exact .cons u h (.zero (tog_ok hT (M_ok hT hb u)))
  | cons u e _ ih => exact .cons u e (ih h)

theorem Chain.back (hT : Valid T) (hb : Balanced T) (c : Chain T k x y) :
    Chain T k (M T y) (M T x) := by
  induction c with
  | zero h => exact .zero (M_ok hT hb h)
  | @cons a b k h e _ ih =>
    have u : OK T (step T a) := tog_ok hT (M_ok hT hb h)
    have r : rest (M T (M T (step T a))) = false := by rw [M_twice hT hb u]; exact e
    have rev := ih.append hT hb r
    have w : step T (M T (step T a)) = M T a := by rw [step,M_twice hT hb u,step,tog_tog]
    rw [w] at rev
    exact rev

theorem Chain.invariant (hT : Valid T) (hb : Balanced T) (c : Chain T k x y) :
    color T y = color T x := by
  induction c with
  | zero _ => rfl
  | cons h r _ ih =>
    rw [ih,step,tog_color (M_ok hT hb h) r,M_color hT hb h,flip_flip]

theorem Chain.size (hT : Valid T) (hb : Balanced T) (c : Chain T k x y) :
    (score T y).d = (score T x).d := by
  rw [← depth,← depth x,c.invariant hT hb]

theorem Chain.sameTime (c : Chain T k x y) (a : rest (M T y) = true)
    (d : Chain T l x z) (b : rest (M T z) = true) : k = l := by
  induction c generalizing l with
  | zero h =>
    cases d with
    | zero => rfl
    | cons _ e _ => rw [e] at a; cases a
  | cons _ e _ ih =>
    cases d with
    | zero => rw [e] at b; cases b
    | cons _ _ d => exact congrArg Nat.succ (ih a d)

theorem Chain.noRepeat (hT : Valid T) (hb : Balanced T) (c : Chain T k x y)
    (start : rest x = true) (d : Chain T l x y) : k = l :=
  (c.back hT hb).sameTime (by rw [M_twice hT hb c.left,start]) (d.back hT hb)
    (by rw [M_twice hT hb c.left,start])

theorem finish (hT : Valid T) (hb : Balanced T) (x : State) (s : rest x = true) (fuel : Nat)
    (xs : List State) (len : xs.length ≤ fuel) (c : Chain T k x y)
    (cover : ∀ j u, k ≤ j → Chain T j x u → u ∈ xs) :
    ∃ l z, Chain T l x z ∧ rest (M T z) = true ∧ l ≤ k + fuel := by
  induction fuel generalizing k y xs with
  | zero =>
    have m := cover k y (Nat.le_refl _) c
    cases xs with
    | nil => cases m
    | cons _ _ => cases len
  | succ n ih =>
    cases e : rest (M T y) with
    | true => exact ⟨k,y,c,e,Nat.le_add_right _ _⟩
    | false =>
      have lt := (cutLen y xs).2 (cover k y (Nat.le_refl _) c)
      have len' : (cutOut y xs).length ≤ n := Nat.le_of_succ_le_succ (Nat.le_trans lt len)
      have h : ∀ j u, k+1 ≤ j → Chain T j x u → u ∈ cutOut y xs := by
        intro j u hj d
        apply cutMem (cover _ _ (Nat.le_of_lt hj) d)
        intro eq
        cases eq
        exact Nat.ne_of_lt hj (c.noRepeat hT hb s d)
      obtain ⟨l,z,d,r,hl⟩ := ih (cutOut y xs) len' (c.append hT hb e) h
      rw [Nat.add_assoc,Nat.add_comm 1 n] at hl
      exact ⟨l,z,d,r,hl⟩

theorem return_exists (hT : Valid T) (hb : Balanced T) {x : State} (h : OK T x) (s : rest x = true) :
    ∃ l z, Chain T l x z ∧ rest (M T z) = true ∧ l ≤ bound T (score T x).d := by
  have e := finish hT hb x s _ _ (Nat.le_of_eq (poolLen T (score T x).d)) (.zero h) (by
    intro j u _ d
    have m := stateIn d.right
    rw [d.size hT hb] at m
    exact m)
  rw [Nat.zero_add] at e
  exact e

def visit (T : Table) (x : State) : State := walk (M T) (bound T (score T x).d) x

theorem Chain.walkEq (c : Chain T k x y) (e : rest (M T y) = true)
    (f : Nat) (h : k ≤ f) : walk (M T) f x = M T y := by
  induction c generalizing f with
  | @zero a _ =>
    cases f with
    | zero => rfl
    | succ f => exact walk_stop _ _ e
  | @cons a b k _ r _ ih =>
    cases f with
    | zero => cases h
    | succ f => rw [walk_step _ _ r]; exact ih e f (Nat.le_of_succ_le_succ h)

theorem firstReturn (hT : Valid T) (hb : Balanced T) {x : State} (h : OK T x) (s : rest x = true) :
    OK T (visit T x) ∧ rest (visit T x) = true ∧ visit T (visit T x) = x ∧
    score T (visit T x) = flip (score T x) := by
  obtain ⟨k,z,c,e,b⟩ := return_exists hT hb h s
  have eq : visit T x = M T z := c.walkEq e _ b
  rw [eq]
  refine ⟨M_ok hT hb c.right,e,?_,?_⟩
  · rw [visit,M_depth hT hb c.right,c.size hT hb,
      (c.back hT hb).walkEq (by rw [M_twice hT hb h,s]) _ b,M_twice hT hb h]
  · rw [← colorRest hT (M_ok hT hb c.right) e,M_color hT hb c.right,c.invariant hT hb,
      colorRest hT h s]

#print axioms bound_uniform
#print axioms step_perm
#print axioms Chain.back
#print axioms return_exists
#print axioms firstReturn
end Narayana
