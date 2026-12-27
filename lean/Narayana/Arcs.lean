import Narayana.AllKCore
import NaturalArithmetic

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

abbrev Arc := Nat × Nat
def Apart (a b : Arc) : Prop := a.2 < b.2 ∧ (b.1 < a.1 ∨ a.2 ≤ b.1)
def Links (n : Nat) : List Arc → Prop
  | [] => True
  | a::A => (0 < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ n) ∧ (∀ b, b ∈ A → Apart a b) ∧ Links n A

def NC (r m : Nat) (A : List Arc) : Prop := A.length = r ∧ Links (m+1+r) A

def Inc : Nat → List Nat → Prop
  | _, [] => True
  | v, x::xs => v < x ∧ Inc x xs
theorem incLow {v w : Nat} {xs : List Nat} (h : w ≤ v) (i : Inc v xs) : Inc w xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨Nat.lt_of_le_of_lt h i.1,i.2⟩
theorem incMem {v x : Nat} {xs : List Nat} (i : Inc v xs) (m : x ∈ xs) : v < x := by
  induction xs generalizing v with
  | nil => cases m
  | cons y ys ih =>
    cases mcons m with
    | inl e => cases e; exact i.1
    | inr e => exact Nat.lt_trans i.1 (ih i.2 e)
theorem incUnique {v : Nat} {xs : List Nat} (i : Inc v xs) : Unique xs := by
  induction xs generalizing v with
  | nil => exact .nil
  | cons y ys ih => exact .cons (fun m => Nat.lt_irrefl _ (incMem i.2 m)) (ih i.2)

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if y < x then y::ins x ys else x::y::ys
def low1 (p : Nat) : List Nat → Bool
  | [] => false
  | y::_ => decide (y < p)

def pop (p : Nat) : List Nat → Nat × List Nat
  | [] => (0,[])
  | x::xs => if low1 p xs then ((pop p xs).1,x::(pop p xs).2) else (x,xs)

def mat : List Nat → List Nat → List Arc
  | _, [] => []
  | xs, p::ps => ((pop p xs).1,p)::mat (pop p xs).2 ps
def lefts (A : List Arc) : List Nat := A.foldr (fun a xs => ins a.1 xs) []
def rights (A : List Arc) : List Nat := A.map Prod.snd

theorem insMem {x y : Nat} {ys : List Nat} : y ∈ ins x ys ↔ y = x ∨ y ∈ ys := by
  induction ys with
  | nil =>
    constructor
    · intro h; exact .inl (msing h)
    · intro h
      cases h with
      | inl e => cases e; exact .head _
      | inr e => cases e
  | cons z zs ih =>
    unfold ins
    by_cases k : z < x
    · rw [ite_eq_left k]
      constructor
      · intro h
        cases mcons h with
        | inl e => cases e; exact .inr (.head _)
        | inr e => exact (ih.mp e).elim .inl (fun t => .inr (.tail _ t))
      · intro h
        cases h with
        | inl e => exact .tail _ (ih.mpr (.inl e))
        | inr e =>
          cases mcons e with
          | inl t => cases t; exact .head _
          | inr t => exact .tail _ (ih.mpr (.inr t))
    · rw [ite_eq_right k]
      constructor
      · intro h; exact mcons h
      · intro h
        cases h with
        | inl e => cases e; exact .head _
        | inr e => exact .tail _ e

theorem insInc {v x : Nat} {ys : List Nat} (i : Inc v ys) (h : v < x) (n : x ∈ ys → False) :
    Inc v (ins x ys) := by
  induction ys generalizing v with
  | nil => exact ⟨h,trivial⟩
  | cons y ys ih =>
    unfold ins
    by_cases k : y < x
    · rw [ite_eq_left k]; exact ⟨i.1,ih i.2 k (fun m => n (.tail _ m))⟩
    · rw [ite_eq_right k]
      refine ⟨h,Nat.lt_of_le_of_ne (Nat.le_of_not_lt k) ?_,i.2⟩
      intro e; cases e; exact n (.head _)

theorem insFront {x : Nat} {ys : List Nat} (i : Inc x ys) : ins x ys = x::ys := by
  cases ys with
  | nil => rfl
  | cons y ys => exact ite_eq_right (fun t => Nat.lt_asymm t i.1)

theorem insLen (x : Nat) (ys : List Nat) : (ins x ys).length = ys.length+1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold ins
    split
    · exact congrArg Nat.succ ih
    · rfl

theorem highTail {p y : Nat} {ys : List Nat} (i : Inc y ys) (h : low1 p ys = false) :
    ∀ z, z ∈ ys → p ≤ z := by
  cases ys with
  | nil => intro z m; cases m
  | cons w ys =>
    have q : p ≤ w := Nat.le_of_not_lt (of_decide_eq_false h)
    intro z m
    cases mcons m with
    | inl e => cases e; exact q
    | inr e => exact Nat.le_trans q (Nat.le_of_lt (incMem i.2 e))

theorem popSpec (p : Nat) {v : Nat} {xs : List Nat} (i : Inc v xs) (h : low1 p xs = true) :
    (pop p xs).1 < p ∧ v < (pop p xs).1 ∧ Inc v (pop p xs).2 ∧
    ins (pop p xs).1 (pop p xs).2 = xs ∧ ∀ y, y ∈ (pop p xs).2 → y < (pop p xs).1 ∨ p ≤ y := by
  induction xs generalizing v with
  | nil => cases h
  | cons x xs ih =>
    have u : pop p (x::xs) = if low1 p xs then ((pop p xs).1,x::(pop p xs).2) else (x,xs) := rfl
    cases k : low1 p xs with
    | true =>
      have u : pop p (x::xs) = ((pop p xs).1,x::(pop p xs).2) := u.trans (ite_eq_left k)
      rw [u]
      obtain ⟨a,b,c,d,e⟩ := ih i.2 k
      refine ⟨a,Nat.lt_trans i.1 b,⟨i.1,c⟩,?_,?_⟩
      · exact (ite_eq_left b).trans (congrArg (List.cons x) d)
      · intro y m
        cases mcons m with
        | inl t => cases t; exact .inl b
        | inr t => exact e y t
    | false =>
      have u : pop p (x::xs) = (x,xs) := u.trans (ite_eq_right (fun t => by rw [k] at t; cases t))
      rw [u]
      exact ⟨of_decide_eq_true h,i.1,incLow (Nat.le_of_lt i.1) i.2,insFront i.2,
        fun y m => .inr (highTail i.2 k y m)⟩

theorem popBelow (p : Nat) {xs : List Nat} {x : Nat} {ps : List Nat} (h : x < p) (b : Below xs ps)
    (q : ∀ y, y ∈ ps → p ≤ y) : Below (pop p (x::xs)).2 ps := by
  induction xs generalizing x ps with
  | nil => exact b
  | cons y ys ih =>
    unfold pop
    cases k : low1 p (y::ys) with
    | true =>
      cases ps with
      | nil => cases b
      | cons r ps =>
        exact ⟨Nat.lt_of_lt_of_le h (q r (.head _)),
          ih (of_decide_eq_true k) b.2 (fun z m => q z (.tail _ m))⟩
    | false => exact b

theorem popIns {p x : Nat} {ys : List Nat} (h : x < p) (s : ∀ y, y ∈ ys → y < x ∨ p ≤ y) :
    pop p (ins x ys) = (x,ys) := by
  have front : ∀ zs, low1 p (ins x zs) = true := by
    intro zs
    cases zs with
    | nil => exact decide_eq_true h
    | cons z zs =>
      unfold ins
      by_cases k : z < x
      · rw [ite_eq_left k]; exact decide_eq_true (Nat.lt_trans k h)
      · rw [ite_eq_right k]; exact decide_eq_true h
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold ins
    by_cases k : y < x
    · rw [ite_eq_left k]
      unfold pop
      rw [front,ih (fun z m => s z (.tail _ m))]; rfl
    · rw [ite_eq_right k]
      have q : p ≤ y := (s y (.head _)).resolve_left k
      unfold pop
      rw [show low1 p (y::ys) = false from decide_eq_false (Nat.not_lt_of_le q)]; rfl

theorem insBelow {x p : Nat} {ys ps : List Nat} (h : x < p) (b : Below ys ps) (c : Inc p ps) :
    Below (ins x ys) (p::ps) := by
  induction ys generalizing p ps with
  | nil =>
    cases ps with
    | nil => exact ⟨h,trivial⟩
    | cons _ _ => cases b
  | cons y ys ih =>
    cases ps with
    | nil => cases b
    | cons q ps =>
      unfold ins
      by_cases k : y < x
      · rw [ite_eq_left k]
        exact ⟨Nat.lt_trans k h,ih (Nat.lt_trans h c.1) b.2 c.2⟩
      · rw [ite_eq_right k]; exact ⟨h,b⟩

theorem leftsMem {A : List Arc} {x : Nat} : x ∈ lefts A ↔ ∃ a, a ∈ A ∧ a.1 = x := by
  induction A with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons a A ih =>
    refine insMem.trans ?_
    constructor
    · intro h
      cases h with
      | inl e => exact ⟨a,.head _,e.symm⟩
      | inr e => obtain ⟨b,m,t⟩ := ih.mp e; exact ⟨b,.tail _ m,t⟩
    · rintro ⟨b,m,t⟩
      cases mcons m with
      | inl e => cases e; exact .inl t.symm
      | inr e => exact .inr (ih.mpr ⟨b,e,t⟩)

theorem leftsLen (A : List Arc) : (lefts A).length = A.length := by
  induction A with
  | nil => rfl
  | cons a A ih => exact (insLen _ _).trans (congrArg Nat.succ ih)

theorem matSpec (n : Nat) {ps xs : List Nat} {v : Nat} (ix : Inc 0 xs) (ip : Inc v ps)
    (b : Below xs ps) (q : ∀ p, p ∈ ps → p ≤ n) :
    Links n (mat xs ps) ∧ lefts (mat xs ps) = xs ∧ rights (mat xs ps) = ps := by
  induction ps generalizing xs v with
  | nil =>
    cases xs with
    | nil => exact ⟨trivial,rfl,rfl⟩
    | cons _ _ => cases b
  | cons p ps ih =>
    cases xs with
    | nil => cases b
    | cons x xs =>
      obtain ⟨a,c,d,e,f⟩ := popSpec p ix (decide_eq_true b.1)
      have r := ih d ip.2 (popBelow p b.1 b.2 (fun y m => Nat.le_of_lt (incMem ip.2 m)))
        (fun y m => q y (.tail _ m))
      refine ⟨⟨⟨c,a,q p (.head _)⟩,?_,r.1⟩,?_,congrArg (List.cons p) r.2.2⟩
      · intro z m
        have z2 : z.2 ∈ ps := by rw [← r.2.2]; exact memMap.mpr ⟨z,m,rfl⟩
        have z1 : z.1 ∈ (pop p (x::xs)).2 := by
          have t := leftsMem.mpr ⟨z,m,rfl⟩
          rw [r.2.1] at t; exact t
        exact ⟨incMem ip.2 z2,f _ z1⟩
      · change ins _ (lefts (mat (pop p (x::xs)).2 ps)) = _
        rw [r.2.1]; exact e

theorem linkSpec {n : Nat} {A : List Arc} (h : Links n A) :
    Inc 0 (lefts A) ∧ Inc 0 (rights A) ∧ Below (lefts A) (rights A) ∧
    (∀ p, p ∈ rights A → p ≤ n) ∧ mat (lefts A) (rights A) = A := by
  induction A with
  | nil => exact ⟨trivial,trivial,trivial,fun _ m => (by cases m),rfl⟩
  | cons a A ih =>
    obtain ⟨⟨h0,h1,h2⟩,h3,h4⟩ := h
    obtain ⟨i1,i2,i3,i4,i5⟩ := ih h4
    have sep : ∀ y, y ∈ lefts A → y < a.1 ∨ a.2 ≤ y := by
      intro y m
      obtain ⟨b,mb,e⟩ := leftsMem.mp m
      rw [← e]; exact (h3 b mb).2
    have up : Inc a.2 (rights A) := by
      have g : ∀ p, p ∈ rights A → a.2 < p := by
        intro p m
        obtain ⟨b,mb,e⟩ := memMap.mp m
        rw [← e]; exact (h3 b mb).1
      cases r : rights A with
      | nil => trivial
      | cons p ps => rw [r] at i2 g; exact ⟨g p (.head _),i2.2⟩
    refine ⟨insInc i1 h0 ?_,⟨Nat.lt_trans h0 h1,up⟩,insBelow h1 i3 up,?_,?_⟩
    · intro m
      cases sep _ m with
      | inl t => exact Nat.lt_irrefl _ t
      | inr t => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 t)
    · intro p m
      cases mcons m with
      | inl e => cases e; exact h2
      | inr e => exact i4 p e
    · change ((pop a.2 (ins a.1 (lefts A))).1,a.2)::mat (pop a.2 (ins a.1 (lefts A))).2 (rights A) = _
      rw [popIns h1 sep]
      exact congrArg (List.cons a) i5

def lift (c : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (x+(c+1))::lift (c+1) xs
def sink (c : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (x-(c+1))::sink (c+1) xs

theorem liftLen (c : Nat) (xs : List Nat) : (lift c xs).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih _)
theorem sinkLen (c : Nat) (xs : List Nat) : (sink c xs).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih _)
theorem sinkLift (c : Nat) (xs : List Nat) : sink c (lift c xs) = xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    change (x+(c+1)-(c+1))::sink (c+1) (lift (c+1) xs) = _
    rw [dropR,ih]
theorem liftSink {c : Nat} {xs : List Nat} (i : Inc c xs) : lift c (sink c xs) = xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    change (x-(c+1)+(c+1))::lift (c+1) (sink (c+1) xs) = _
    rw [rejoinR i.1,ih (incLow i.1 i.2)]

theorem riseLift {v c : Nat} {xs : List Nat} (h : Rise v xs) : Inc (v+c) (lift c xs) := by
  induction xs generalizing v c with
  | nil => trivial
  | cons x xs ih => exact ⟨Nat.succ_le_succ (Nat.add_le_add_right h.1 c),ih h.2⟩
theorem riseSink {v c : Nat} {xs : List Nat} (h : Inc (v+c) xs) : Rise v (sink c xs) := by
  induction xs generalizing v c with
  | nil => trivial
  | cons x xs ih =>
    have e : x-(c+1)+(c+1) = x := rejoinR (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left c v)) h.1)
    refine ⟨?_,ih (by rw [e]; exact h.2)⟩
    have k := h.1
    rw [← e] at k
    exact NatLemmas.le_of_add_le_add_right c (Nat.le_of_succ_le_succ k)
theorem belowLift {c : Nat} {xs ps : List Nat} (h : Below xs ps) : Below (lift c xs) (lift c ps) := by
  induction xs generalizing c ps with
  | nil => cases ps with
    | nil => trivial
    | cons _ _ => cases h
  | cons x xs ih => cases ps with
    | nil => cases h
    | cons p ps => exact ⟨Nat.add_lt_add_right h.1 _,ih h.2⟩
theorem belowSink {c : Nat} {xs ps : List Nat} (h : Below xs ps) (i : Inc c xs) (k : Inc c ps) :
    Below (sink c xs) (sink c ps) := by
  induction xs generalizing c ps with
  | nil => cases ps with
    | nil => trivial
    | cons _ _ => cases h
  | cons x xs ih => cases ps with
    | nil => cases h
    | cons p ps =>
      refine ⟨?_,ih h.2 (incLow i.1 i.2) (incLow k.1 k.2)⟩
      apply Nat.lt_of_add_lt_add_right (n := c+1)
      rw [rejoinR i.1,rejoinR k.1]; exact h.1
theorem climbRise {v H : Nat} {ps : List Nat} (h : Climb v ps H) : Rise v ps := by
  induction ps generalizing v with
  | nil => trivial
  | cons p ps ih => exact ⟨h.1,ih h.2⟩
theorem climbLift {v c H : Nat} {ps : List Nat} (h : Climb v ps H) :
    ∀ q, q ∈ lift c ps → q ≤ H+(c+ps.length) := by
  induction ps generalizing v c with
  | nil => intro q m; cases m
  | cons p ps ih =>
    intro q m
    cases mcons m with
    | inl e =>
      cases e
      exact Nat.add_le_add (climbTop h.2) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) c)
    | inr e =>
      have t := ih h.2 q e
      rw [Nat.add_right_comm c 1] at t
      exact t
theorem climbSink {v c H : Nat} {ps : List Nat} (h : Inc (v+c) ps)
    (b : ∀ q, q ∈ ps → q ≤ H+(c+ps.length)) (e : v+c ≤ H+(c+ps.length)) : Climb v (sink c ps) H := by
  induction ps generalizing v c with
  | nil =>
    change v+c ≤ H+c at e
    exact NatLemmas.le_of_add_le_add_right c e
  | cons p ps ih =>
    have r : p-(c+1)+(c+1) = p := rejoinR (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left c v)) h.1)
    have g : c+(p::ps).length = c+1+ps.length := (Nat.add_right_comm c 1 ps.length).symm
    refine ⟨(riseSink h).1,ih (by rw [r]; exact h.2) ?_ ?_⟩
    · intro q m
      rw [← g]; exact b q (.tail _ m)
    · rw [r,← g]; exact b p (.head _)

def toPoint (A : List Arc) : Pt := ⟨sink 0 (lefts A),sink 0 (rights A)⟩
def ofPoint (s : Pt) : List Arc := mat (lift 0 s.xs) (lift 0 s.ps)

theorem ncPoint {r m : Nat} {A : List Arc} (h : NC r m A) :
    Good r m (toPoint A) ∧ ofPoint (toPoint A) = A := by
  obtain ⟨a,b,c,d,e⟩ := linkSpec h.2
  have l : (rights A).length = r := (mapLength _ _).trans h.1
  refine ⟨⟨(sinkLen _ _).trans ((leftsLen _).trans h.1),(sinkLen _ _).trans l,riseSink a,
    climbSink b ?_ (Nat.zero_le _),belowSink c a b⟩,?_⟩
  · intro q k
    rw [l,Nat.zero_add]; exact d q k
  · change mat (lift 0 (sink 0 (lefts A))) (lift 0 (sink 0 (rights A))) = A
    rw [liftSink a,liftSink b,e]

theorem pointNC {r m : Nat} {s : Pt} (h : Good r m s) :
    NC r m (ofPoint s) ∧ toPoint (ofPoint s) = s ∧
    lefts (ofPoint s) = lift 0 s.xs ∧ rights (ofPoint s) = lift 0 s.ps := by
  obtain ⟨lx,lp,a,c,b⟩ := h
  have k := matSpec (m+1+r) (riseLift (c := 0) a) (riseLift (c := 0) (climbRise c)) (belowLift b) (by
    intro p t
    have q := climbLift c p t
    rw [lp,Nat.zero_add] at q; exact q)
  refine ⟨⟨?_,k.1⟩,?_,k.2.1,k.2.2⟩
  · rw [← leftsLen,show lefts (ofPoint s) = lift 0 s.xs from k.2.1,liftLen,lx]
  · change Pt.mk (sink 0 (lefts (ofPoint s))) (sink 0 (rights (ofPoint s))) = s
    rw [show lefts (ofPoint s) = lift 0 s.xs from k.2.1,
      show rights (ofPoint s) = lift 0 s.ps from k.2.2,sinkLift,sinkLift]

#print axioms matSpec
#print axioms linkSpec
#print axioms ncPoint
#print axioms pointNC
end Narayana
