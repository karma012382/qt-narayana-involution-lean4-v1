import Narayana.Arcs

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def ncSkip (A : List Arc) : Nat := total A (fun a => a.2-(a.1+1))

def ground (n : Nat) : List Nat := (seq n).map Nat.succ

def maxima (n : Nat) (A : List Arc) : List Nat := sift (fun t => !has t (A.map Prod.fst)) (ground n)

def minimaBelow (n : Nat) (A : List Arc) (p : Nat) : Nat :=
  total (ground n) (fun t => if decide (t < p) && !has t (A.map Prod.snd) then 1 else 0)

def endAt (n : Nat) (A : List Arc) (p : Nat) : Nat := pick 0 (maxima n A) (minimaBelow n A p - 1)

def scan (n : Nat) (A : List Arc) : List Nat → List Nat → Nat → Nat
  | [], _, _ => 0
  | _::_, [], _ => 0
  | x::xs, p::ps, last =>
    if last < x then (n - endAt n A p) + scan n A xs ps (endAt n A p) else scan n A xs ps last
def ncMingarc (n : Nat) (A : List Arc) : Nat := scan n A (lefts A) (rights A) 0

theorem insSum (x : Nat) (ys : List Nat) (f : Nat → Nat) : total (ins x ys) f = f x + total ys f := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold ins
    split
    · change f y + total (ins x ys) f = f x + (f y + total ys f)
      rw [ih]
      generalize total ys f = t
      generalize f x = a
      generalize f y = b
      nring [a,b,t]
    · rfl
theorem leftsSum (A : List Arc) (f : Nat → Nat) : total (lefts A) f = total A (fun a => f a.1) := by
  induction A with
  | nil => rfl
  | cons a A ih => exact (insSum _ _ _).trans (congrArg (f a.1 + ·) ih)

theorem skipAdd {xs ps : List Nat} (h : Below xs ps) :
    skipSum xs ps + total xs (fun x => x+1) = total ps (fun p => p) := by
  induction xs generalizing ps with
  | nil => cases ps with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih => cases ps with
    | nil => cases h
    | cons p ps =>
      change p-(x+1)+skipSum xs ps + (x+1+total xs (fun x => x+1)) = p + total ps (fun p => p)
      rw [← ih h.2]
      have e : p-(x+1)+(x+1) = p := rejoinR h.1
      generalize p-(x+1) = d at e ⊢
      rw [← e]
      generalize skipSum xs ps = a
      generalize total xs (fun x => x+1) = b
      nring [d,x,a,b]
theorem ncSkipAdd {n : Nat} {A : List Arc} (h : Links n A) :
    ncSkip A + total A (fun a => a.1+1) = total A (fun a => a.2) := by
  unfold ncSkip
  rw [← totPlus]
  have g : ∀ a, a ∈ A → a.1 < a.2 := by
    intro a m
    induction A with
    | nil => cases m
    | cons b A ih =>
      cases mcons m with
      | inl e => cases e; exact h.1.2.1
      | inr e => exact ih h.2.2 e
  exact totEq _ (fun a m => rejoinR (g a m))

theorem sinkSkip {c : Nat} {xs ps : List Nat} (h : Below xs ps) (i : Inc c xs) :
    skipSum (sink c xs) (sink c ps) = skipSum xs ps := by
  induction xs generalizing c ps with
  | nil => cases ps with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih => cases ps with
    | nil => cases h
    | cons p ps =>
      change p-(c+1)-(x-(c+1)+1) + skipSum (sink (c+1) xs) (sink (c+1) ps) = p-(x+1) + skipSum xs ps
      rw [ih h.2 (incLow i.1 i.2)]
      have e : x-(c+1)+(c+1) = x := rejoinR i.1
      have f : p-(c+1)+(c+1) = p := rejoinR (Nat.le_trans i.1 (Nat.le_of_lt h.1))
      have g := dropBothR (p-(c+1)) (x-(c+1)+1) (c+1)
      rw [f,Nat.add_right_comm,e] at g
      rw [g]

theorem skipNC {r m : Nat} {A : List Arc} (h : NC r m A) : ncSkip A = skip (toPoint A) := by
  obtain ⟨a,b,c,_,_⟩ := linkSpec h.2
  change _ = skipSum (sink 0 (lefts A)) (sink 0 (rights A))
  rw [sinkSkip c a]
  have u := skipAdd c
  rw [leftsSum A (fun x => x+1),show total (rights A) (fun p => p) = total A (fun a => a.2) from totMap _ _ _,
    ← ncSkipAdd h.2] at u
  exact (cancel u).symm

theorem belowTotal (y : Nat) (xs : List Nat) :
    below y xs = total xs (fun x => if decide (x < y) then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if x < y then below y xs + 1 else below y xs) = (if decide (x < y) then 1 else 0) + total xs _
    rw [← ih]
    by_cases h : x < y
    · rw [ite_eq_left h,ite_eq_left (decide_eq_true h),Nat.add_comm]
    · rw [ite_eq_right h,ite_eq_right (fun t => h (of_decide_eq_true t)),Nat.zero_add]

theorem groundMem {n t : Nat} : t ∈ ground n ↔ 0 < t ∧ t ≤ n := by
  constructor
  · intro h
    obtain ⟨a,m,e⟩ := memMap.mp h
    cases e
    exact ⟨Nat.zero_lt_succ _,inSeq.mp m⟩
  · rintro ⟨a,b⟩
    exact memMap.mpr ⟨t-1,inSeq.mpr (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_of_eq (rejoinR a))) b),rejoinR a⟩
theorem groundUnique (n : Nat) : Unique (ground n) :=
  mapUnique (seqUnique n) _ (fun _ _ _ _ e => Nat.succ.inj e)
theorem incSucc {v : Nat} {xs : List Nat} (h : Inc v xs) : Inc (v+1) (xs.map Nat.succ) := by
  induction xs generalizing v with
  | nil => trivial
  | cons x xs ih => exact ⟨Nat.succ_lt_succ h.1,ih h.2⟩
theorem groundInc (n : Nat) : Inc 0 (ground n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨Nat.zero_lt_succ _,incSucc ih⟩

theorem groundCount {n y : Nat} (h0 : 0 < y) (h : y ≤ n+1) :
    total (ground n) (fun t => if decide (t < y) then 1 else 0) + 1 = y := by
  rw [ground,totMap]
  induction n with
  | zero =>
    exact Nat.le_antisymm h0 h
  | succ n ih =>
    by_cases k : y ≤ n+1
    · rw [lastTerm,ite_eq_right (fun t => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (of_decide_eq_true t) k))]
      exact ih k
    · have e : y = n+1+1 := Nat.le_antisymm h (Nat.lt_of_not_le k)
      rw [totEq (g := fun _ => 1) (seq (n+1)) (fun t m => ite_eq_left (decide_eq_true (by
        rw [e]; exact Nat.succ_lt_succ (inSeq.mp m)))),totOne,seqLen,e]

theorem freeBelow {n y : Nat} {xs : List Nat} (i : Inc 0 xs) (b : ∀ x, x ∈ xs → x ≤ n)
    (h0 : 0 < y) (h : y ≤ n+1) :
    total (ground n) (fun t => if decide (t < y) && !has t xs then 1 else 0) + below y xs + 1 = y := by
  have a := groundCount h0 h
  rw [splitCount (ground n) (fun t => decide (t < y)) (fun t => has t xs)] at a
  have c : total (ground n) (fun t => if decide (t < y) && has t xs then 1 else 0) = below y xs := by
    rw [belowTotal]
    refine transfer (groundUnique n) (incUnique i) _ _ (fun t => t) (fun t => t) ?_ ?_
    · intro t _ p
      exact ⟨hasMem.mp (both p).2,(both p).1,rfl⟩
    · intro t m p
      refine ⟨groundMem.mpr ⟨incMem i m,b t m⟩,?_,rfl⟩
      rw [p,show has t xs = true from hasMem.mpr m]; rfl
  rw [c] at a
  rw [Nat.add_comm _ (below y xs)]
  exact a

theorem noneBelow {v y : Nat} {L : List Nat} (i : Inc v L) (h : y ≤ v) (p : Nat → Bool) :
    total L (fun t => if decide (t < y) && p t then 1 else 0) = 0 := by
  apply totOff
  intro t m
  apply ite_eq_right
  intro q
  exact Nat.lt_irrefl _ (Nat.lt_trans (of_decide_eq_true (both q).1) (Nat.lt_of_le_of_lt h (incMem i m)))

theorem pickSift {v y : Nat} {L : List Nat} (p : Nat → Bool) (i : Inc v L) (m : y ∈ L)
    (h : p y = true) :
    pick 0 (sift p L) (total L (fun t => if decide (t < y) && p t then 1 else 0)) = y := by
  induction L generalizing v with
  | nil => cases m
  | cons a L ih =>
    rw [tot]
    change pick 0 (if p a then a::sift p L else sift p L) _ = y
    by_cases e : y = a
    · cases e
      rw [ite_eq_left h,noneBelow i.2 (Nat.le_refl _) p,
        show (if decide (y < y) && p y then 1 else 0) = 0 from
          ite_eq_right (fun q => Nat.lt_irrefl _ (of_decide_eq_true (both q).1))]
      rfl
    · have my : y ∈ L := (mcons m).resolve_left e
      have lt : a < y := incMem i.2 my
      rw [decide_eq_true lt]
      cases q : p a with
      | true =>
        rw [ite_eq_left rfl,show (if (true && true) = true then 1 else 0) = 1 from rfl,Nat.add_comm]
        exact ih i.2 my
      | false =>
        rw [ite_eq_right (fun t => by cases t),ite_eq_right (fun t => by cases t),Nat.zero_add]
        exact ih i.2 my

theorem belowNone {v P : Nat} {X : List Nat} (h : Rise v X) (k : P ≤ v) :
    below P X = 0 ∧ ∀ i, i < X.length → P ≤ readV X i := by
  induction X generalizing v with
  | nil => exact ⟨rfl,fun _ l => (Nat.not_succ_le_zero _ l).elim⟩
  | cons x xs ih =>
    have t := ih h.2 (Nat.le_trans k h.1)
    refine ⟨?_,?_⟩
    · change (if x < P then below P xs + 1 else below P xs) = 0
      rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_trans k h.1))]; exact t.1
    · intro i l
      cases i with
      | zero => exact Nat.le_trans k h.1
      | succ i => exact t.2 i (Nat.le_of_succ_le_succ l)

theorem cutRise {v P : Nat} {X : List Nat} (h : Rise v X) {i : Nat} (l : i < X.length) :
    readV X i < P ↔ i < below P X := by
  induction X generalizing v i with
  | nil => exact (Nat.not_succ_le_zero _ l).elim
  | cons x xs ih =>
    change _ ↔ i < (if x < P then below P xs + 1 else below P xs)
    by_cases k : x < P
    · rw [ite_eq_left k]
      cases i with
      | zero => exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => k⟩
      | succ i =>
        have t := ih h.2 (Nat.le_of_succ_le_succ l)
        exact ⟨fun q => Nat.succ_lt_succ (t.mp q),fun q => t.mpr (Nat.lt_of_succ_lt_succ q)⟩
    · have z := belowNone h.2 (Nat.le_of_not_lt k)
      rw [ite_eq_right k,z.1]
      constructor
      · intro q
        cases i with
        | zero => exact (k q).elim
        | succ i => exact (Nat.not_lt_of_le (z.2 i (Nat.le_of_succ_le_succ l)) q).elim
      · intro q; exact (Nat.not_succ_le_zero _ q).elim

theorem countCut {y K : Nat} {xs : List Nat} (hK : K ≤ xs.length)
    (h : ∀ i, i < xs.length → (readV xs i < y ↔ i < K)) : below y xs = K := by
  induction xs generalizing K with
  | nil => exact (Nat.eq_zero_of_le_zero hK).symm
  | cons x xs ih =>
    change (if x < y then below y xs + 1 else below y xs) = K
    have z : x < y ↔ 0 < K := h 0 (Nat.zero_lt_succ _)
    cases K with
    | zero =>
      rw [ite_eq_right (fun t => Nat.lt_irrefl 0 (z.mp t))]
      refine ih (Nat.zero_le _) (fun i l => ?_)
      have t := h (i+1) (Nat.succ_lt_succ l)
      exact ⟨fun q => (Nat.not_succ_le_zero _ (t.mp q)).elim,fun q => (Nat.not_succ_le_zero _ q).elim⟩
    | succ K =>
      rw [ite_eq_left (z.mpr (Nat.zero_lt_succ _))]
      refine congrArg Nat.succ (ih (Nat.le_of_succ_le_succ hK) (fun i l => ?_))
      have t := h (i+1) (Nat.succ_lt_succ l)
      exact ⟨fun q => Nat.lt_of_succ_lt_succ (t.mp q),fun q => t.mpr (Nat.succ_lt_succ q)⟩

theorem readLift (c : Nat) (X : List Nat) {i : Nat} (l : i < X.length) :
    readV (lift c X) i = readV X i + (c+i+1) := by
  induction X generalizing c i with
  | nil => exact (Nat.not_succ_le_zero _ l).elim
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      refine (ih (c+1) (Nat.le_of_succ_le_succ l)).trans ?_
      change readV xs i + _ = readV xs i + _
      rw [Nat.add_right_comm c 1 i]; rfl
theorem memRead {xs : List Nat} {x : Nat} (h : x ∈ xs) : ∃ i, i < xs.length ∧ readV xs i = x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases mcons h with
    | inl e => exact ⟨0,Nat.zero_lt_succ _,e.symm⟩
    | inr e => obtain ⟨i,l,t⟩ := ih e; exact ⟨i+1,Nat.succ_lt_succ l,t⟩
theorem riseRead {v : Nat} {X : List Nat} (h : Rise v X) {i j : Nat} (k : i ≤ j) (l : j < X.length) :
    readV X i ≤ readV X j := by
  induction X generalizing v i j with
  | nil => exact (Nat.not_succ_le_zero _ l).elim
  | cons x xs ih =>
    cases j with
    | zero => cases Nat.eq_zero_of_le_zero k; exact Nat.le_refl _
    | succ j =>
      cases i with
      | zero => exact (belowNone h.2 (Nat.le_refl x)).2 j (Nat.le_of_succ_le_succ l)
      | succ i => exact ih h.2 (Nat.le_of_succ_le_succ k) (Nat.le_of_succ_le_succ l)
theorem belowRead {xs ps : List Nat} (h : Below xs ps) {i : Nat} (l : i < xs.length) :
    readV xs i < readV ps i := by
  induction xs generalizing ps i with
  | nil => exact (Nat.not_succ_le_zero _ l).elim
  | cons x xs ih => cases ps with
    | nil => cases h
    | cons p ps => cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 (Nat.le_of_succ_le_succ l)
theorem belowLe (y : Nat) (xs : List Nat) : below y xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change (if x < y then below y xs + 1 else below y xs) ≤ xs.length+1
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih
theorem aboveBelow (y : Nat) (xs : List Nat) : below y xs + above y xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if x < y then below y xs + 1 else below y xs) +
      (if x < y then above y xs else above y xs + 1) = xs.length+1
    rw [← ih]
    split
    · exact Nat.add_right_comm _ _ _
    · rfl

theorem afterEnd {v P : Nat} {X : List Nat} (h : Rise v X) {i : Nat} (l : i < X.length) :
    (P + below P X < readV X i + (0+i+1) ↔ below P X ≤ i) ∧
    (readV X i + (0+i+1) < P + below P X ↔ i < below P X) := by
  have c := cutRise (P := P) h l
  rw [Nat.zero_add]
  generalize below P X = K at c ⊢
  generalize readV X i = x at c ⊢
  by_cases k : i < K
  · have q := c.mpr k
    have s : x+(i+1) < P+K := Nat.lt_of_lt_of_le (Nat.add_lt_add_right q (i+1)) (Nat.add_le_add_left k P)
    exact ⟨⟨fun t => (Nat.lt_asymm s t).elim,fun t => (Nat.not_lt_of_le t k).elim⟩,
      ⟨fun _ => k,fun _ => s⟩⟩
  · have q : P ≤ x := Nat.le_of_not_lt (fun t => k (c.mp t))
    have s : P+K < x+(i+1) := Nat.lt_of_le_of_lt (Nat.add_le_add q (Nat.le_of_not_lt k)) (Nat.lt_succ_self _)
    exact ⟨⟨fun _ => Nat.le_of_not_lt k,fun _ => s⟩,
      ⟨fun t => (Nat.lt_asymm s t).elim,fun t => (k t).elim⟩⟩

theorem hasSame {xs ys : List Nat} (h : ∀ t, t ∈ xs ↔ t ∈ ys) (t : Nat) : has t xs = has t ys := by
  cases a : has t xs with
  | true => exact (hasMem.mpr ((h t).mp (hasMem.mp a))).symm
  | false =>
    cases b : has t ys with
    | false => rfl
    | true => rw [show has t xs = true from hasMem.mpr ((h t).mpr (hasMem.mp b))] at a; cases a

theorem endValue {r m : Nat} {s : Pt} (h : Good r m s) {j : Nat} (l : j < r) :
    endAt (m+1+r) (ofPoint s) (readV s.ps j + (0+j+1)) = readV s.ps j + below (readV s.ps j) s.xs := by
  obtain ⟨_,_,le,re⟩ := pointNC h
  obtain ⟨lx,lp,a,c,b⟩ := h
  have cr := climbRise c
  have jp : j < s.ps.length := by rw [lp]; exact l
  have jx : j < s.xs.length := by rw [lx]; exact l
  have ph : readV s.ps j ≤ m+1 := climbBound c j jp
  have xp : readV s.xs j < readV s.ps j := belowRead b jx

  have mb : minimaBelow (m+1+r) (ofPoint s) (readV s.ps j + (0+j+1)) = readV s.ps j := by
    have k : below (readV s.ps j + (0+j+1)) (lift 0 s.ps) = j := by
      apply countCut (by rw [liftLen]; exact Nat.le_of_lt jp)
      intro i li
      rw [liftLen] at li
      rw [readLift 0 _ li]
      constructor
      · intro q
        apply Nat.lt_of_not_le
        intro t
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le q
          (Nat.add_le_add (riseRead cr t li) (Nat.succ_le_succ (Nat.add_le_add_left t 0))))
      · intro t
        exact Nat.add_lt_add_of_le_of_lt (riseRead cr (Nat.le_of_lt t) jp)
          (Nat.succ_lt_succ (Nat.add_lt_add_left t 0))
    have f := freeBelow (n := m+1+r) (y := readV s.ps j + (0+j+1)) (riseLift (c := 0) cr) (by
        intro p t
        have q := climbLift c p t
        rw [lp,Nat.zero_add] at q; exact q) (Nat.zero_lt_succ _) (by
        refine Nat.le_succ_of_le (Nat.add_le_add ph ?_)
        rw [Nat.zero_add]; exact l)
    unfold minimaBelow
    change total _ (fun t => if decide _ && !has t (rights (ofPoint s)) then 1 else 0) = _
    rw [re]
    rw [k,Nat.add_assoc,Nat.zero_add] at f
    rw [Nat.zero_add]
    exact cancel f

  have K := belowLe (readV s.ps j) s.xs
  rw [lx] at K
  have pos : 0 < readV s.ps j + below (readV s.ps j) s.xs :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) xp) (Nat.le_add_right _ _)
  have top : readV s.ps j + below (readV s.ps j) s.xs ≤ m+1+r := Nat.add_le_add ph K
  have ix : Inc 0 (lift 0 s.xs) := riseLift (c := 0) a
  have bx : ∀ x, x ∈ lift 0 s.xs → x ≤ m+1+r := by
    intro x t
    obtain ⟨i,li,e⟩ := memRead t
    rw [liftLen] at li
    rw [readLift 0 _ li] at e
    rw [← e]
    have li' : i < r := by rw [← lx]; exact li
    refine Nat.add_le_add ?_ (by rw [Nat.zero_add]; exact li')
    exact Nat.le_trans (Nat.le_of_lt (belowRead b li)) (climbBound c i (by rw [lp]; exact li'))
  have cnt : below (readV s.ps j + below (readV s.ps j) s.xs) (lift 0 s.xs) = below (readV s.ps j) s.xs := by
    apply countCut (by rw [liftLen]; exact belowLe _ _)
    intro i li
    rw [liftLen] at li
    rw [readLift 0 _ li]
    exact (afterEnd a li).2
  have out : has (readV s.ps j + below (readV s.ps j) s.xs) (lift 0 s.xs) = false := by
    cases q : has (readV s.ps j + below (readV s.ps j) s.xs) (lift 0 s.xs) with
    | false => rfl
    | true =>
      obtain ⟨i,li,e⟩ := memRead (hasMem.mp q)
      rw [liftLen] at li
      rw [readLift 0 _ li] at e
      have t := afterEnd (P := readV s.ps j) a li
      rw [e] at t
      by_cases z : i < below (readV s.ps j) s.xs
      · exact (Nat.lt_irrefl _ (t.2.mpr z)).elim
      · exact (Nat.lt_irrefl _ (t.1.mpr (Nat.le_of_not_lt z))).elim
  have f := freeBelow ix bx pos (Nat.le_succ_of_le top)
  rw [cnt] at f
  have g := pickSift (fun t => !has t (lift 0 s.xs)) (groundInc (m+1+r)) (groundMem.mpr ⟨pos,top⟩)
    (by rw [out]; rfl)
  unfold endAt
  rw [mb]
  have same : maxima (m+1+r) (ofPoint s) = sift (fun t => !has t (lift 0 s.xs)) (ground (m+1+r)) := by
    have e : ∀ t, has t ((ofPoint s).map Prod.fst) = has t (lift 0 s.xs) := by
      rw [← le]
      apply hasSame
      intro t
      exact (memMap.trans leftsMem.symm)
    have gen : ∀ L : List Nat, sift (fun t => !has t ((ofPoint s).map Prod.fst)) L =
        sift (fun t => !has t (lift 0 s.xs)) L := by
      intro L
      induction L with
      | nil => rfl
      | cons x L ih =>
        change (if !has x _ then x::sift _ L else sift _ L) = (if !has x _ then x::sift _ L else sift _ L)
        rw [e x,ih]
    exact gen _
  rw [same]
  have idx : readV s.ps j - 1 = total (ground (m+1+r)) (fun t =>
      if decide (t < readV s.ps j + below (readV s.ps j) s.xs) && !has t (lift 0 s.xs) then 1 else 0) := by
    generalize total (ground (m+1+r)) _ = T at f
    have u : T+1 = readV s.ps j := by
      rw [Nat.add_right_comm] at f; exact cancel f
    rw [← u]; rfl
  rw [idx]
  exact g

theorem scanArcs {r m : Nat} {s : Pt} (h : Good r m s) : ∀ (Xs Ps : List Nat) (j nx last : Nat),
    j + Xs.length = r → Ps.length = Xs.length →
    (∀ i, i < Xs.length → readV Xs i = readV s.xs (j+i)) →
    (∀ i, i < Ps.length → readV Ps i = readV s.ps (j+i)) →
    j ≤ nx → (∀ i, i < r → (last < readV s.xs i + (0+i+1) ↔ nx ≤ i)) →
    scan (m+1+r) (ofPoint s) (lift j Xs) (lift j Ps) last = arcs s.xs (m+1) Ps j nx := by
  intro Xs
  induction Xs with
  | nil =>
    intro Ps j nx last _ lp _ _ _ _
    cases Ps with
    | nil => rfl
    | cons _ _ => cases lp
  | cons x Xs ih =>
    intro Ps j nx last lj lp hx hp hj hl
    cases Ps with
    | nil => cases lp
    | cons p Ps =>
      have jr : j < r := by
        rw [← lj]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) j)
      have ex : x = readV s.xs j := hx 0 (Nat.zero_lt_succ _)
      have ep : p = readV s.ps j := hp 0 (Nat.zero_lt_succ _)
      have lj' : j+1+Xs.length = r := by rw [Nat.add_right_comm]; exact lj
      have hx' : ∀ i, i < Xs.length → readV Xs i = readV s.xs (j+1+i) := by
        intro i l
        rw [Nat.add_right_comm]; exact hx (i+1) (Nat.succ_lt_succ l)
      have hp' : ∀ i, i < Ps.length → readV Ps i = readV s.ps (j+1+i) := by
        intro i l
        rw [Nat.add_right_comm]; exact hp (i+1) (Nat.succ_lt_succ l)
      have ev := endValue h jr
      rw [Nat.zero_add,← ep] at ev
      have hc := hl j jr
      rw [Nat.zero_add,← ex] at hc
      change (if last < x+(j+1) then ((m+1+r) - endAt (m+1+r) (ofPoint s) (p+(j+1))) +
          scan (m+1+r) (ofPoint s) (lift (j+1) Xs) (lift (j+1) Ps) (endAt (m+1+r) (ofPoint s) (p+(j+1)))
          else scan (m+1+r) (ofPoint s) (lift (j+1) Xs) (lift (j+1) Ps) last) =
        (if j = nx then ((m+1)-p) + above p s.xs + arcs s.xs (m+1) Ps (j+1) (below p s.xs)
          else arcs s.xs (m+1) Ps (j+1) nx)
      by_cases e : j = nx
      · rw [ite_eq_left e,ite_eq_left (hc.mpr (Nat.le_of_eq e.symm)),ev]
        obtain ⟨lx,lps,a,c,b⟩ := h
        have xp : readV s.xs j < readV s.ps j := belowRead b (by rw [lx]; exact jr)
        have jk : j < below p s.xs := by
          rw [ep]; exact (cutRise a (by rw [lx]; exact jr)).mp xp
        rw [ih Ps (j+1) (below p s.xs) (p + below p s.xs) lj' (Nat.succ.inj lp) hx' hp' jk
          (fun i l => (afterEnd a (by rw [lx]; exact l)).1)]
        apply congrArg (· + _)
        have ph : p ≤ m+1 := by rw [ep]; exact climbBound c j (by rw [lps]; exact jr)
        have ab := aboveBelow p s.xs
        rw [lx] at ab
        have g : m+1-p+p = m+1 := rejoinR ph
        generalize m+1-p = d at g ⊢
        rw [← g,← ab]
        generalize below p s.xs = K
        generalize above p s.xs = Q
        rw [show d+p+(K+Q) = (d+Q)+(p+K) from by nring [d,p,K,Q],dropR]
      · have lt : j < nx := Nat.lt_of_le_of_ne hj e
        rw [ite_eq_right e,ite_eq_right (fun t => Nat.not_lt_of_le (hc.mp t) lt)]
        exact ih Ps (j+1) nx last lj' (Nat.succ.inj lp) hx' hp' lt hl

theorem mingarcNC {r m : Nat} {s : Pt} (h : Good r m s) :
    ncMingarc (m+1+r) (ofPoint s) = mingarc m s := by
  obtain ⟨_,_,le,re⟩ := pointNC h
  unfold ncMingarc
  rw [le,re]
  refine scanArcs h s.xs s.ps 0 0 0 ?_ ?_ ?_ ?_ (Nat.le_refl _) ?_
  · rw [Nat.zero_add]; exact h.1
  · rw [h.1,h.2.1]
  · intro i _; rw [Nat.zero_add]
  · intro i _; rw [Nat.zero_add]
  · intro i _
    exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_left _ _)⟩

theorem ncStats {r m : Nat} {A : List Arc} (h : NC r m A) :
    ncSkip A = skip (toPoint A) ∧ ncMingarc (m+1+r) A = mingarc m (toPoint A) := by
  refine ⟨skipNC h,?_⟩
  have g := ncPoint h
  have e := mingarcNC g.1
  rw [g.2] at e; exact e

def ncTau (r m : Nat) (A : List Arc) : List Arc := ofPoint (tau r m (toPoint A))

theorem nc_exchange_conditional (r : Nat) (hb : Balanced (tableFor r)) (m : Nat) {A : List Arc}
    (h : NC r m A) :
    NC r m (ncTau r m A) ∧ ncTau r m (ncTau r m A) = A ∧
    ncSkip (ncTau r m A) = ncMingarc (m+1+r) A ∧ ncMingarc (m+1+r) (ncTau r m A) = ncSkip A := by
  obtain ⟨g,back⟩ := ncPoint h
  obtain ⟨g',inv,s1,s2⟩ := point_result r hb m g
  obtain ⟨n',p',_,_⟩ := pointNC g'
  have a := ncStats h
  have b := ncStats n'
  change toPoint (ncTau r m A) = _ at p'
  change ncSkip (ncTau r m A) = skip (toPoint (ncTau r m A)) ∧
    ncMingarc (m+1+r) (ncTau r m A) = mingarc m (toPoint (ncTau r m A)) at b
  rw [p'] at b
  refine ⟨n',?_,?_,?_⟩
  · change ofPoint (tau r m (toPoint (ncTau r m A))) = A
    rw [p',inv,back]
  · rw [b.1,s1,a.2]
  · rw [b.2,s2,a.1]

#print axioms skipNC
#print axioms endValue
#print axioms scanArcs
#print axioms ncStats
#print axioms nc_exchange_conditional
end Narayana
