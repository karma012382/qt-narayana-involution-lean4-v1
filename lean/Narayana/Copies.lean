import Narayana.Table

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

theorem countHit (x : Nat × Nat) (xs : List (Nat × Nat)) : count x (x::xs) = count x xs + 1 :=
  ite_eq_left rfl
theorem countMiss {x y : Nat × Nat} (h : x ≠ y) (xs : List (Nat × Nat)) :
    count x (y::xs) = count x xs := ite_eq_right h
theorem countUp (x y : Nat × Nat) (xs : List (Nat × Nat)) : count x xs ≤ count x (y::xs) := by
  by_cases h : x = y
  · rw [h,countHit]; exact Nat.le_succ _
  · rw [countMiss h]; exact Nat.le_refl _

structure Inv (r : Nat) (seen : List (Nat × Nat)) (u h l c d : Nat) : Prop where
  budget : u + h + d + l ≤ r
  ch : c ≤ h
  start : l = 0 → c = 0 ∧ d = 0
  later : ∀ i j, l < j → count (i,j) seen = 0
  visits : ∀ i, 0 < count (i,l) ((h,l)::seen) →
    count (i,l) ((h,l)::seen) ≤ d+1 ∧ count (i,l) ((h,l)::seen) + c ≤ i+1 ∧
    count (i,l) ((h,l)::seen) + i ≤ d+1+h ∧ count (i,l) ((h,l)::seen) + c ≤ h+1

theorem invStart (r : Nat) : Inv r [] r 0 0 0 0 where
  budget := Nat.le_refl _
  ch := Nat.le_refl _
  start _ := ⟨rfl,rfl⟩
  later _ _ _ := rfl
  visits i h := by
    by_cases e : i = 0
    · cases e; exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    · rw [countMiss (fun t : (i,0) = (0,0) => e (congrArg Prod.fst t))] at h
      exact (Nat.lt_irrefl _ h).elim

variable {r u h l c d : Nat} {seen : List (Nat × Nat)}

theorem emit (v : Inv r seen u h l c d) : (h,l,count (h,l) seen) ∈ cells r := by
  have q := v.visits h (by rw [countHit]; exact Nat.zero_lt_succ _)
  rw [countHit] at q
  have nd : count (h,l) seen ≤ d := Nat.le_of_succ_le_succ q.1
  have nh : count (h,l) seen ≤ h := by
    have a := q.2.1
    exact (by lin [count (h,l) seen,c,h] using a)
  refine cellMem.mpr ⟨?_,?_⟩
  · have a := v.budget
    change h + l ≤ r
    lin [h,l,u,d,r] using a
  · change count (h,l) seen < mult r h l
    unfold mult
    by_cases h0 : h = 0
    · rw [ite_eq_left h0]
      rw [h0] at nh ⊢
      exact Nat.lt_succ_of_le nh
    · rw [ite_eq_right h0]
      by_cases l0 : l = 0
      · rw [ite_eq_left l0]
        rw [(v.start l0).2] at nd
        exact Nat.lt_succ_of_le nd
      · rw [ite_eq_right l0,Nat.add_comm 1]
        apply Nat.lt_succ_of_le
        have a : count (h,l) seen ≤ max h l := by
          rw [Nat.max_def]
          split
          · exact Nat.le_trans nh ‹_›
          · exact nh
        have b : count (h,l) seen ≤ r - h - l := by
          have e : r - h - l = r - (h + l) := subs r h l
          have w := v.budget
          have z : (h+l) + count (h,l) seen ≤ r := by
            lin [h,l,u,d,r,count (h,l) seen] using w, nd
          obtain ⟨k,hk⟩ := Nat.le.dest z
          rw [e,← hk,Nat.add_assoc,WidthFour.drop]
          exact Nat.le_add_right _ _
        rw [Nat.min_def]
        split
        · exact a
        · exact b
where
  subs (a b c : Nat) : a - b - c = a - (b + c) := by
    induction c with
    | zero => rfl
    | succ c ih => exact congrArg Nat.pred ih

theorem pairNe {i k j : Nat} (h : i ≠ k) : (i,j) ≠ (k,j) := fun t => h (congrArg Prod.fst t)

theorem laterKeep (v : ∀ i j, l < j → count (i,j) seen = 0) :
    ∀ i j, l < j → count (i,j) ((h,l)::seen) = 0 := by
  intro i j hj
  rw [countMiss (fun t => Nat.ne_of_lt hj (congrArg Prod.snd t).symm)]
  exact v i j hj

theorem stepX (v : Inv r seen (u+1) h l c d) : Inv r ((h,l)::seen) u (h+1) l c d where
  budget := by have a := v.budget; lin [u,h,d,l,r] using a
  ch := Nat.le_succ_of_le v.ch
  start := v.start
  later := laterKeep v.later
  visits i hi := by
    have c1 := v.ch
    by_cases e : i = h+1
    · cases e
      rw [countHit]
      cases k : count (h+1,l) ((h,l)::seen) with
      | zero =>
        refine ⟨?_,?_,?_,?_⟩
        · lin [d]
        · lin [c,h] using c1
        · lin [d,h]
        · lin [c,h] using c1
      | succ n =>
        have q := v.visits (h+1) (by rw [k]; exact Nat.zero_lt_succ _)
        rw [k] at q
        obtain ⟨_,q2,q3,q4⟩ := q
        refine ⟨?_,?_,?_,?_⟩
        · lin [d,n,h] using q3
        · lin [c,n,h] using q4
        · lin [d,n,h] using q3
        · lin [c,n,h] using q4
    · rw [countMiss (pairNe e)] at hi ⊢
      obtain ⟨q1,q2,q3,q4⟩ := v.visits i hi
      refine ⟨q1,q2,?_,Nat.le_succ_of_le q4⟩
      exact Nat.le_trans q3 (Nat.le_succ _)

theorem stepP (v : Inv r seen u (h+1) l (c+1) d) : Inv r ((h+1,l)::seen) u h l c (d+1) where
  budget := by have a := v.budget; lin [u,h,d,l,r] using a
  ch := Nat.le_of_succ_le_succ v.ch
  start e := (nz _ (v.start e).1).elim
  later := laterKeep v.later
  visits i hi := by
    have c1 := Nat.le_of_succ_le_succ v.ch
    by_cases e : i = h
    · cases e
      rw [countHit]
      cases k : count (h,l) ((h+1,l)::seen) with
      | zero =>
        refine ⟨?_,?_,?_,?_⟩
        · lin [d]
        · lin [c,h] using c1
        · lin [d,h]
        · lin [c,h] using c1
      | succ n =>
        have q := v.visits h (by rw [k]; exact Nat.zero_lt_succ _)
        rw [k] at q
        obtain ⟨q1,q2,_,_⟩ := q
        refine ⟨?_,?_,?_,?_⟩
        · lin [d,n] using q1
        · lin [c,n,h] using q2
        · lin [d,n,h] using q1
        · lin [c,n,h] using q2
    · rw [countMiss (pairNe e)] at hi ⊢
      obtain ⟨q1,q2,q3,q4⟩ := v.visits i hi
      generalize count (i,l) ((h+1,l)::seen) = n at q1 q2 q3 q4
      refine ⟨?_,?_,?_,?_⟩
      · lin [d,n] using q1
      · lin [c,n,i] using q2
      · lin [d,n,h,i] using q3
      · lin [c,n,h] using q4

theorem stepS (v : Inv r seen u (h+1) l 0 d) : Inv r ((h+1,l)::seen) u h (l+1) h 0 where
  budget := by have a := v.budget; lin [u,h,d,l,r] using a
  ch := Nat.le_refl _
  start e := (nz _ e).elim
  later i j hj := laterKeep v.later i j (Nat.lt_of_succ_lt hj)
  visits i hi := by
    have z := laterKeep (h := h+1) v.later i (l+1) (Nat.lt_succ_self _)
    by_cases e : i = h
    · cases e
      rw [countHit,z]
      refine ⟨Nat.le_refl _,?_,?_,?_⟩ <;> lin [h]
    · rw [countMiss (pairNe e),z] at hi
      exact (Nat.lt_irrefl _ hi).elim

theorem taggedIn (w : List Bool) (dy : IsWord w u h) (v : Inv r seen u h l c d) :
    ∀ t, t ∈ tagged seen (dirsOf w h l c) → t ∈ cells r := by
  induction w generalizing u h l c d seen with
  | nil =>
    intro t m
    change t ∈ [(h,l,count (h,l) seen)] at m
    rw [msing m]; exact emit v
  | cons b w ih =>
    intro t m
    have k : t = (h,l,count (h,l) seen) → t ∈ cells r := fun e => e ▸ emit v
    cases b with
    | true =>
      obtain ⟨u',e,dy⟩ := dy
      cases e
      cases mcons (show t ∈ (h,l,count (h,l) seen) :: tagged ((h,l)::seen) (dirsOf w (h+1) l c) from m) with
      | inl e => exact k e
      | inr m => exact ih dy (stepX v) t m
    | false =>
      obtain ⟨h',e,dy⟩ := dy
      cases e
      cases c with
      | zero =>
        cases mcons (show t ∈ (h'+1,l,count (h'+1,l) seen) ::
            tagged ((h'+1,l)::seen) (dirsOf w h' (l+1) h') from m) with
        | inl e => exact k e
        | inr m => exact ih dy (stepS v) t m
      | succ c =>
        cases mcons (show t ∈ (h'+1,l,count (h'+1,l) seen) ::
            tagged ((h'+1,l)::seen) (dirsOf w h' l c) from m) with
        | inl e => exact k e
        | inr m => exact ih dy (stepP v) t m

theorem taggedLow (xs seen : List (Nat × Nat)) :
    ∀ t, t ∈ tagged seen xs → count (t.1,t.2.1) seen ≤ t.2.2 := by
  induction xs generalizing seen with
  | nil => intro t m; cases m
  | cons x xs ih =>
    intro t m
    cases mcons (show t ∈ (x.1,x.2,count x seen) :: tagged (x::seen) xs from m) with
    | inl e => rw [e]; exact Nat.le_refl _
    | inr m => exact Nat.le_trans (countUp _ _ _) (ih _ t m)

theorem taggedUnique (xs seen : List (Nat × Nat)) : Unique (tagged seen xs) := by
  induction xs generalizing seen with
  | nil => exact .nil
  | cons x xs ih =>
    refine .cons ?_ (ih _)
    intro m
    have e := taggedLow xs (x::seen) _ m
    dsimp only at e
    rw [show count (x.1,x.2) (x::seen) = count x seen + 1 from countHit x seen] at e
    exact Nat.not_succ_le_self _ e

theorem taggedDirs (xs seen : List (Nat × Nat)) :
    (tagged seen xs).map (fun t => (t.1,t.2.1)) = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) (ih _)

theorem insideIn {w : List Bool} (dy : IsWord w r 0) :
    ∀ t, t ∈ tagged [] (dirsOf w 0 0 0) → t ∈ cells r := taggedIn w dy (invStart r)

theorem insideLt {w : List Bool} (dy : IsWord w r 0) :
    ∀ j, j ∈ insideOf r w → j < (cells r).length := by
  intro j m
  obtain ⟨t,mt,e⟩ := memMap.mp m
  rw [← e]
  exact (rankPick cz (insideIn dy t mt)).1

theorem insideUnique {w : List Bool} (dy : IsWord w r 0) : Unique (insideOf r w) := by
  apply mapUnique (taggedUnique _ _)
  intro x y mx my e
  have a := (rankPick cz (insideIn dy x mx)).2
  have b := (rankPick cz (insideIn dy y my)).2
  rw [← a,← b,e]

theorem insideSlots {w : List Bool} (dy : IsWord w r 0) :
    (insideOf r w).map (tableFor r).slot = (dirsOf w 0 0 0).map (fun x => Wt.mk 1 x.1 x.2) := by
  have h := insideIn dy
  have e := taggedDirs (dirsOf w 0 0 0) []
  unfold insideOf
  rw [mapmap]
  refine Eq.trans ?_ (congrArg (List.map (fun x : Nat × Nat => Wt.mk 1 x.1 x.2)) e)
  rw [mapmap]
  apply mapEq
  intro t m
  have k := rankPick cz (h t m)
  rw [slotFor k.1,k.2]

theorem dirsLen (w : List Bool) (h l c : Nat) : (dirsOf w h l c).length = w.length + 1 := by
  induction w generalizing h l c with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => exact congrArg Nat.succ (ih _ _ _)
    | false => cases c <;> exact congrArg Nat.succ (ih _ _ _)

theorem taggedLen (seen xs : List (Nat × Nat)) : (tagged seen xs).length = xs.length := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih _)

theorem insideLen {w : List Bool} (dy : IsWord w r 0) : (insideOf r w).length = r + r + 1 := by
  rw [insideOf,mapLength,taggedLen,dirsLen,wordLen w r 0 dy]

#print axioms emit
#print axioms taggedIn
#print axioms insideUnique
#print axioms insideSlots
#print axioms insideLen
end Narayana
