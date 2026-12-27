import WidthSix.Pool
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def step (x : State) := T (M x)
inductive Chain : Nat → State → State → Prop where
  | zero {x : State} : OK x → Chain 0 x x
  | cons {x y : State} {k : Nat} :
      OK x → rest (M x) = false → Chain k (step x) y → Chain (k+1) x y

variable {x y z : State} {k l : Nat}

theorem Chain.left (c : Chain k x y) : OK x := by
  cases c with
  | zero h | cons h _ _ => exact h

theorem Chain.right (c : Chain k x y) : OK y := by
  induction c with
  | zero h => exact h
  | cons _ _ _ ih => exact ih

theorem Chain.append (c : Chain k x y) (h : rest (M y) = false) : Chain (k+1) x (step y) := by
  induction c with
  | zero u => exact .cons u h (.zero (TOK (Mok u)))
  | cons u e _ ih => exact .cons u e (ih h)

theorem Chain.back (c : Chain k x y) : Chain k (M y) (M x) := by
  induction c with
  | zero h => exact .zero (Mok h)
  | @cons a b k h e _ ih =>
    have u : OK (step a) := TOK (Mok h)
    have r : rest (M (M (step a))) = false := by rw [Minv u]; exact e
    have rev := ih.append r
    have w : step (M (step a)) = M a := by rw [step,Minv u,step,Tinv]
    rw [w] at rev
    exact rev

theorem Chain.invariant (c : Chain k x y) : orient y = orient x := by
  induction c with
  | zero _ => rfl
  | cons h r _ ih =>
    rw [ih,step,Torient (Mok h) r,Morient h,flip_flip]

theorem Chain.size (c : Chain k x y) : (score y).d = (score x).d := by
  rw [← depth,← depth x,c.invariant]

theorem Chain.sameTime (c : Chain k x y) (a : rest (M y) = true)
    (d : Chain l x z) (b : rest (M z) = true) : k = l := by
  induction c generalizing l with
  | zero h =>
    cases d with
    | zero => rfl
    | cons _ e _ => rw [e] at a; cases a
  | cons _ e _ ih =>
    cases d with
    | zero => rw [e] at b; cases b
    | cons _ _ d => exact congrArg Nat.succ (ih a d)

theorem Chain.noRepeat (c : Chain k x y) (start : rest x = true) (d : Chain l x y) : k = l :=
  c.back.sameTime (by rw [Minv c.left,start]) d.back (by rw [Minv c.left,start])

theorem finish (x : State) (s : rest x = true) (fuel : Nat)
    (xs : List State) (len : xs.length ≤ fuel) (c : Chain k x y)
    (cover : ∀ j u, k ≤ j → Chain j x u → u ∈ xs) :
    ∃ l z, Chain l x z ∧ rest (M z) = true ∧ l ≤ k + fuel := by
  induction fuel generalizing k y xs with
  | zero =>
    have m := cover k y (Nat.le_refl _) c
    cases xs with
    | nil => cases m
    | cons _ _ => cases len
  | succ n ih =>
    cases e : rest (M y) with
    | true => exact ⟨k,y,c,e,Nat.le_add_right _ _⟩
    | false =>
      have lt := (cutLen y xs).2 (cover k y (Nat.le_refl _) c)
      have len' : (cutOut y xs).length ≤ n := Nat.le_of_succ_le_succ (Nat.le_trans lt len)
      have h : ∀ j u, k+1 ≤ j → Chain j x u → u ∈ cutOut y xs := by
        intro j u hj d
        apply cutMem (cover _ _ (Nat.le_of_lt hj) d)
        intro eq
        cases eq
        exact Nat.ne_of_lt hj (c.noRepeat s d)
      obtain ⟨l,z,d,r,hl⟩ := ih (cutOut y xs) len' (c.append e) h
      rw [Nat.add_assoc,Nat.add_comm 1 n] at hl
      exact ⟨l,z,d,r,hl⟩

theorem first {x : State} (h : OK x) (s : rest x = true) :
    ∃ l z, Chain l x z ∧ rest (M z) = true ∧ l ≤ bound (score x).d := by
  have e := finish x s _ _ (Nat.le_of_eq (poolLen (score x).d)) (.zero h) (by
    intro j u _ d
    have m := stateIn d.right
    rw [d.size] at m
    exact m)
  rw [Nat.zero_add] at e
  exact e

def walk (fuel : Nat) (x : State) : State :=
  Nat.rec M (fun _ f a => if rest (M a) then M a else f (step a)) fuel x
def visit (x : State) := walk (bound (score x).d) x

theorem Chain.walkEq (c : Chain k x y) (e : rest (M y) = true)
    (f : Nat) (h : k ≤ f) : walk f x = M y := by
  induction c generalizing f with
  | @zero a _ =>
    cases f with
    | zero => rfl
    | succ f => exact ite_eq_left e
  | @cons a b k _ r _ ih =>
    cases f with
    | zero => cases h
    | succ f =>
      change (if rest (M a) then M a else walk f (step a)) = _
      rw [r]; exact ih e f (Nat.le_of_succ_le_succ h)

theorem firstReturn {x : State} (h : OK x) (s : rest x = true) :
    OK (visit x) ∧ rest (visit x) = true ∧ visit (visit x) = x ∧
    score (visit x) = flip (score x) := by
  obtain ⟨k,z,c,e,b⟩ := first h s
  have eq : visit x = M z := c.walkEq e _ b
  rw [eq]
  refine ⟨Mok c.right,e,?_,?_⟩
  · rw [visit,Mdepth c.right,c.size,c.back.walkEq (by rw [Minv h,s]) _ b,Minv h]
  · rw [← orientRest (Mok c.right) e,Morient c.right,c.invariant,orientRest h s]

#print axioms Chain.noRepeat
#print axioms first
#print axioms firstReturn
end WidthSix
