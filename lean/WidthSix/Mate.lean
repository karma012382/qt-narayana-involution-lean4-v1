import WidthSix.Balance
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {A : Type}

def pick (d : A) (xs : List A) (n : Nat) : A :=
  xs.foldr (fun a f i => Nat.casesOn i a f) (fun _ => d) n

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

def defaultAtom : Atom := ⟨row0,[]⟩
def mate (x : Atom) : Atom :=
  if label x = flip (label x) then x else
    pick defaultAtom (bucket (flip (label x))) (rank x (bucket (label x)))

theorem mateOK {x : Atom} (h : Legal x) :
    Legal (mate x) ∧ label (mate x) = flip (label x) ∧ mate (mate x) = x := by
  by_cases e : label x = flip (label x)
  · have m : mate x = x := ite_eq_left e
    rw [m,m]; exact ⟨h,e,rfl⟩
  have m : x ∈ bucket (label x) := fibreMem.mpr ⟨inAtoms.mpr h,rfl⟩
  obtain ⟨lt,r⟩ := rankPick defaultAtom m
  rw [balance (labelSmall h)] at lt
  have q : mate x ∈ bucket (flip (label x)) ∧
      rank (mate x) (bucket (flip (label x))) = rank x (bucket (label x)) := by
    rw [mate,ite_eq_right e]
    exact pickRank defaultAtom (fibreUnique _ atomsUnique) _ lt
  obtain ⟨ha,hl⟩ := fibreMem.mp q.1
  refine ⟨inAtoms.mp ha,hl,?_⟩
  rw [mate,hl,flip_flip,ite_eq_right (Ne.symm e),q.2,r]

theorem mateWeight {x : Atom} (h : Legal x) :
    raw (mate x) = turn (decide (odd (mate x).bits = odd x.bits)) (raw x) := by
  have e := (mateOK h).2.1
  unfold label at e
  cases a : odd (mate x).bits <;> cases b : odd x.bits <;> rw [a,b] at e
  · exact e
  · exact e
  · exact congrArg flip e
  · exact congrArg flip e

#print axioms mateOK
#print axioms mateWeight
end WidthSix
