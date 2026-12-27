import Narayana.Partition

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def bottoms (s : Pt) : List Nat := 0::s.xs
def tops (m : Nat) (s : Pt) : List Nat := s.ps ++ [m+1]
def cellsOf : List Nat → List Nat → Nat
  | [], _ => 0
  | _::_, [] => 0
  | b::bs, t::ts => (t-b) + cellsOf bs ts
def area (m : Nat) (s : Pt) : Nat := cellsOf (bottoms s) (tops m s)

def copies (n l : Nat) (rest : List Nat) : List Nat := Nat.rec rest (fun _ xs => l::xs) n
def labelsFrom (r m : Nat) (s : Pt) (fuel : Nat) : Nat → Nat → Nat → List Nat :=
  Nat.rec (fun _ _ _ => []) (fun _ f j y l =>
    let t := readV (tops m s) j
    let j' := below t s.xs
    copies ((t-y)+(j'-j)) l (if j < r then f j' t (l+1) else [])) fuel
def bounceLabels (r m : Nat) (s : Pt) : List Nat := labelsFrom r m s (r+1) 0 0 1
def bounce (r m : Nat) (s : Pt) : Nat := total (bounceLabels r m s) (fun l => l)

theorem copiesSum (n l : Nat) (rest : List Nat) :
    total (copies n l rest) (fun x => x) = l*n + total rest (fun x => x) ∧
    (copies n l rest).length = n + rest.length := by
  induction n with
  | zero => exact ⟨(Nat.zero_add _).symm,(Nat.zero_add _).symm⟩
  | succ n ih =>
    constructor
    · change l + total (copies n l rest) (fun x => x) = _
      rw [ih.1]
      generalize total rest (fun x => x) = t
      nring [l,n,t]
    · change (copies n l rest).length + 1 = _
      rw [ih.2,Nat.add_right_comm]

theorem areaStep {xs ps : List Nat} {b v H : Nat} (h : Below xs ps) (hb : b ≤ v) (c : Climb v ps H) :
    cellsOf (b::xs) (ps ++ [H]) + b = H + xs.length + skipSum xs ps := by
  induction xs generalizing ps b v with
  | nil => cases ps with
    | nil => exact rejoinR (Nat.le_trans hb c)
    | cons _ _ => cases h
  | cons x xs ih => cases ps with
    | nil => cases h
    | cons p ps =>
      have t := ih h.2 (Nat.le_of_lt h.1) c.2
      change (p-b) + cellsOf (x::xs) (ps ++ [H]) + b = H + (xs.length+1) + (p-(x+1) + skipSum xs ps)
      have e : p-b+b = p := rejoinR (Nat.le_trans hb c.1)
      have f : p-(x+1)+(x+1) = p := rejoinR h.1
      generalize cellsOf (x::xs) (ps ++ [H]) = A at t ⊢
      generalize skipSum xs ps = S at t ⊢
      generalize xs.length = L at t ⊢
      generalize p-(x+1) = d at f ⊢
      generalize p-b = g at e ⊢
      apply cancel (a := x)
      rw [show g+A+b+x = (g+b)+(A+x) from by nring [g,A,b,x],e,t,← f]
      nring [d,x,H,L,S]

theorem areaSkip {r m : Nat} {s : Pt} (h : Good r m s) : area m s = (m+1+r) + skip s := by
  have t := areaStep h.2.2.2.2 (Nat.le_refl 0) h.2.2.2.1
  rw [h.1] at t
  exact t

theorem dropCons {xs : List Nat} {j : Nat} (l : j < xs.length) :
    xs.drop j = readV xs j :: xs.drop (j+1) := by
  induction xs generalizing j with
  | nil => exact (Nat.not_succ_le_zero _ l).elim
  | cons x xs ih => cases j with
    | zero => rfl
    | succ j => exact ih (Nat.le_of_succ_le_succ l)
theorem dropAll (xs : List Nat) : xs.drop xs.length = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih
theorem topsIn {m : Nat} {s : Pt} {j : Nat} (l : j < s.ps.length) :
    readV (tops m s) j = readV s.ps j := by
  unfold tops
  generalize s.ps = ps at l ⊢
  induction ps generalizing j with
  | nil => exact (Nat.not_succ_le_zero _ l).elim
  | cons p ps ih => cases j with
    | zero => rfl
    | succ j => exact ih (Nat.le_of_succ_le_succ l)
theorem topsEnd (m : Nat) (s : Pt) : readV (tops m s) s.ps.length = m+1 := by
  unfold tops
  generalize s.ps = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih

theorem arcsJump (X : List Nat) (H : Nat) (ps : List Nat) : ∀ (d a : Nat), a+d ≤ ps.length →
    arcs X H (ps.drop a) a (a+d) = arcs X H (ps.drop (a+d)) (a+d) (a+d) := by
  intro d
  induction d with
  | zero => intro a _; rfl
  | succ d ih =>
    intro a h
    have lt : a < a+(d+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) a)
    rw [dropCons (Nat.lt_of_lt_of_le lt h)]
    change (if a = a+(d+1) then _ else arcs X H (ps.drop (a+1)) (a+1) (a+(d+1))) = _
    rw [ite_eq_right (Nat.ne_of_lt lt)]
    have t := ih (a+1) (by rw [Nat.add_right_comm]; exact h)
    rw [Nat.add_right_comm a 1 d] at t
    exact t

theorem allBelow {r m : Nat} {s : Pt} (h : Good r m s) : below (m+1) s.xs = r := by
  obtain ⟨lx,lp,_,c,b⟩ := h
  apply countCut (by rw [lx]; exact Nat.le_refl _)
  intro i l
  rw [lx] at l
  exact ⟨fun _ => l,fun _ => Nat.lt_of_lt_of_le (belowRead b (by rw [lx]; exact l))
    (climbBound c i (by rw [lp]; exact l))⟩

theorem subSplit {a b c : Nat} (h : a ≤ b) (k : b ≤ c) : (b-a)+(c-b) = c-a := by
  have e := rejoinR h
  have f := rejoinR k
  generalize b-a = x at e ⊢
  generalize c-b = y at f ⊢
  rw [← f,← e,show y+(x+a) = (x+y)+a from by nring [x,y,a],dropR]

theorem labelsSum {r m : Nat} {s : Pt} (h : Good r m s) : ∀ (fuel j y l : Nat),
    r < fuel + j → j ≤ r → y ≤ readV (tops m s) j →
    total (labelsFrom r m s fuel j y l) (fun x => x) =
      l*((m+1-y)+(r-j)) + arcs s.xs (m+1) (s.ps.drop j) j j ∧
    (labelsFrom r m s fuel j y l).length = (m+1-y)+(r-j) := by
  obtain ⟨lx,lp,a,c,b⟩ := id h
  intro fuel
  induction fuel with
  | zero => intro j y l q k; rw [Nat.zero_add] at q; exact (Nat.not_lt_of_le k q).elim
  | succ fuel ih =>
    intro j y l q k hy
    by_cases lt : j < r
    · have jp : j < s.ps.length := by rw [lp]; exact lt
      have jx : j < s.xs.length := by rw [lx]; exact lt
      rw [topsIn jp] at hy
      have ph : readV s.ps j ≤ m+1 := climbBound c j jp
      have jk : j < below (readV s.ps j) s.xs := (cutRise a jx).mp (belowRead b jx)
      have kr : below (readV s.ps j) s.xs ≤ r := by rw [← lx]; exact belowLe _ _
      have ab := aboveBelow (readV s.ps j) s.xs
      have jump := arcsJump s.xs (m+1) s.ps (below (readV s.ps j) s.xs - (j+1)) (j+1)
        (by rw [rejoin jk,lp]; exact kr)
      rw [rejoin jk] at jump
      have later := ih (below (readV s.ps j) s.xs) (readV s.ps j) (l+1)
        (by
          refine Nat.lt_of_lt_of_le q ?_
          rw [Nat.add_right_comm fuel 1 j]
          exact Nat.add_le_add_left jk fuel) kr (by
          by_cases z : below (readV s.ps j) s.xs < r
          · rw [topsIn (by rw [lp]; exact z)]
            exact riseRead (climbRise c) (Nat.le_of_lt jk) (by rw [lp]; exact z)
          · have e : below (readV s.ps j) s.xs = s.ps.length := by
              rw [lp]; exact Nat.le_antisymm kr (Nat.le_of_not_lt z)
            rw [e,topsEnd]; exact ph)
      have unfoldL : labelsFrom r m s (fuel+1) j y l =
          copies ((readV s.ps j - y)+(below (readV s.ps j) s.xs - j)) l
            (labelsFrom r m s fuel (below (readV s.ps j) s.xs) (readV s.ps j) (l+1)) := by
        change copies ((readV (tops m s) j - y)+(below (readV (tops m s) j) s.xs - j)) l
          (if j < r then _ else []) = _
        rw [topsIn jp,ite_eq_left lt]; rfl
      have cs := copiesSum ((readV s.ps j - y)+(below (readV s.ps j) s.xs - j)) l
        (labelsFrom r m s fuel (below (readV s.ps j) s.xs) (readV s.ps j) (l+1))
      rw [unfoldL,cs.1,cs.2,later.1,later.2,dropCons jp]
      have arcsStep : arcs s.xs (m+1) (readV s.ps j :: s.ps.drop (j+1)) j j =
          (m+1-readV s.ps j) + above (readV s.ps j) s.xs +
            arcs s.xs (m+1) (s.ps.drop (j+1)) (j+1) (below (readV s.ps j) s.xs) := ite_eq_left rfl
      rw [arcsStep,jump,← subSplit hy ph,← subSplit (Nat.le_of_lt jk) kr]
      have ae : above (readV s.ps j) s.xs = r - below (readV s.ps j) s.xs := by
        rw [← lx,← ab,drop]
      rw [ae]
      generalize arcs s.xs (m+1) (s.ps.drop (below (readV s.ps j) s.xs)) _ _ = R
      generalize readV s.ps j - y = x1
      generalize below (readV s.ps j) s.xs - j = x2
      generalize m+1 - readV s.ps j = x3
      generalize r - below (readV s.ps j) s.xs = x4
      exact ⟨by nring [x1,x2,x3,x4,l,R],by nring [x1,x2,x3,x4]⟩
    · have e : j = r := Nat.le_antisymm k (Nat.le_of_not_lt lt)
      subst e
      have te : readV (tops m s) j = m+1 := by
        have t := topsEnd m s
        rw [lp] at t; exact t
      have unfoldL : labelsFrom j m s (fuel+1) j y l = copies ((m+1-y)+(j-j)) l [] := by
        change copies ((readV (tops m s) j - y)+(below (readV (tops m s) j) s.xs - j)) l
          (if j < j then _ else []) = _
        rw [te,allBelow h,ite_eq_right lt]
      have cs := copiesSum ((m+1-y)+(j-j)) l []
      have dr : s.ps.drop j = [] := by
        have t := dropAll s.ps
        rw [lp] at t; exact t
      rw [unfoldL,cs.1,cs.2,dr]
      exact ⟨rfl,rfl⟩

theorem bounceMingarc {r m : Nat} {s : Pt} (h : Good r m s) :
    bounce r m s = (m+1+r) + mingarc m s ∧ (bounceLabels r m s).length = m+1+r := by
  have t := labelsSum h (r+1) 0 0 1 (Nat.lt_succ_self _) (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨?_,t.2⟩
  refine t.1.trans ?_
  rw [Nat.one_mul]; rfl

theorem poly_exchange_conditional (r : Nat) (hb : Balanced (tableFor r)) (m : Nat) {s : Pt}
    (h : Good r m s) :
    Good r m (tau r m s) ∧ tau r m (tau r m s) = s ∧
    area m (tau r m s) = bounce r m s ∧ bounce r m (tau r m s) = area m s := by
  obtain ⟨g,i,a,b⟩ := point_result r hb m h
  refine ⟨g,i,?_,?_⟩
  · rw [areaSkip g,(bounceMingarc h).1,a]
  · rw [areaSkip h,(bounceMingarc g).1,b]

#print axioms areaSkip
#print axioms bounceMingarc
#print axioms poly_exchange_conditional
end Narayana
