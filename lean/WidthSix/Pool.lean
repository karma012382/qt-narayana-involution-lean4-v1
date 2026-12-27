import WidthSix.Reflection
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def vectors (k m : Nat) : List Vec :=
  Nat.rec [[]] (fun _ vs => bindL (seq (m+1)) (fun a => vs.map (List.cons a))) k

def pool (m : Nat) := bindL atoms fun x => (vectors 29 m).map (State.mk x)
def bound (m : Nat) := 11010048 * (m+1)^29

theorem vectorsIn {v : Vec} {m : Nat} (h : ∀ j, j < v.length → readV v j ≤ m) :
    v ∈ vectors v.length m := by
  induction v with
  | nil => exact .head _
  | cons x xs ih =>
    change x::xs ∈ bindL (seq (m+1)) (fun a => (vectors xs.length m).map (List.cons a))
    exact mbind.mpr ⟨x,inSeq.mpr (Nat.succ_le_succ (h 0 (Nat.zero_lt_succ _))),
      memMap.mpr ⟨xs,ih (fun j hj => h (j+1) (Nat.succ_lt_succ hj)),rfl⟩⟩

theorem stateIn {z : State} (h : OK z) : z ∈ pool (score z).d := by
  refine mbind.mpr ⟨z.x,inAtoms.mpr h.1,memMap.mpr ⟨z.v,?_,rfl⟩⟩
  rw [← show z.v.length = 29 from h.2.1]
  apply vectorsIn
  intro j hj
  rw [show z.v.length = 29 from h.2.1] at hj
  have e : readV z.v j ≤ total ix (readV z.v) := contained (inSeq.mpr hj) _
  exact Nat.le_trans e (Nat.le_add_left _ _)

theorem seqLen (n : Nat) : (seq n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ((mapLength (seq n) Nat.succ).trans ih)

theorem totConst {A : Type} (xs : List A) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons a xs ih =>
    rw [tot,ih,List.length_cons,Nat.add_comm,dist,Nat.one_mul]

theorem bindLen {A B : Type} (xs : List A) (f : A → List B) (c : Nat)
    (h : ∀ x, (f x).length = c) : (bindL xs f).length = xs.length * c := by
  rw [← totOne,totBind,← totConst]
  apply totEq
  intro x _
  exact (totOne _).trans (h x)

theorem vecLen (k m : Nat) : (vectors k m).length = (m+1)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (bindL (seq (m+1)) (fun a => (vectors k m).map (List.cons a))).length = _
    rw [bindLen _ _ ((m+1)^k) (fun a => (mapLength _ _).trans ih),seqLen,Nat.pow_succ,Nat.mul_comm]

theorem poolLen (m : Nat) : (pool m).length = bound m := by
  rw [pool,bindLen _ _ ((m+1)^29) (fun a => (mapLength _ _).trans (vecLen _ _)),cardinality]
  rfl

variable {A : Type} [DecidableEq A]
def cutOut (a : A) (xs : List A) :=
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

#print axioms stateIn
#print axioms poolLen
#print axioms cutLen
end WidthSix
