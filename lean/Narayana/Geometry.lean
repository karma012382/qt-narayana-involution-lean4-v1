import Narayana.Copies

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

structure Pt where
  xs : List Nat
  ps : List Nat
  deriving DecidableEq

def Rise : Nat → List Nat → Prop
  | _, [] => True
  | v, x::xs => v ≤ x ∧ Rise x xs
def Climb : Nat → List Nat → Nat → Prop
  | v, [], H => v ≤ H
  | v, p::ps, H => v ≤ p ∧ Climb p ps H
def Below : List Nat → List Nat → Prop
  | [], [] => True
  | [], _::_ => False
  | _::_, [] => False
  | x::xs, p::ps => x < p ∧ Below xs ps

def Good (r m : Nat) (s : Pt) : Prop :=
  s.xs.length = r ∧ s.ps.length = r ∧ Rise 0 s.xs ∧ Climb 0 s.ps (m+1) ∧ Below s.xs s.ps

def skipSum : List Nat → List Nat → Nat
  | [], _ => 0
  | _::_, [] => 0
  | x::xs, p::ps => (p-(x+1)) + skipSum xs ps
def below (p : Nat) (X : List Nat) : Nat := X.foldr (fun x n => if x < p then n+1 else n) 0
def above (p : Nat) (X : List Nat) : Nat := X.foldr (fun x n => if x < p then n else n+1) 0

def arcs (X : List Nat) (H : Nat) : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | p::ps, j, nx =>
    if j = nx then (H-p) + above p X + arcs X H ps (j+1) (below p X) else arcs X H ps (j+1) nx

def skip (s : Pt) : Nat := skipSum s.xs s.ps
def mingarc (m : Nat) (s : Pt) : Nat := arcs s.xs (m+1) s.ps 0 0

def bump (e : Bool) : Nat := if e then 1 else 0
def hd : Vec → Nat
  | [] => 0
  | a::_ => a
def tl : Vec → Vec
  | [] => []
  | _::g => g

def outX : List Bool → Bool → Nat → Vec → List Nat
  | [], _, _, _ => []
  | true::w, _, v, g => (v+hd g) :: outX w true (v+hd g) (tl g)
  | false::w, e, v, g => outX w false (v+hd g+bump e) (tl g)
def outP : List Bool → Bool → Nat → Vec → List Nat
  | [], _, _, _ => []
  | true::w, _, v, g => outP w true (v+hd g) (tl g)
  | false::w, e, v, g => (v+hd g+bump e) :: outP w false (v+hd g+bump e) (tl g)
def outH : List Bool → Bool → Nat → Vec → Nat
  | [], e, v, g => v+hd g+bump e
  | true::w, _, v, g => outH w true (v+hd g) (tl g)
  | false::w, e, v, g => outH w false (v+hd g+bump e) (tl g)

def goX (z : List Bool × Vec) (g : Nat) : List Bool × Vec := (true::z.1,g::z.2)
def goP (z : List Bool × Vec) (g : Nat) : List Bool × Vec := (false::z.1,g::z.2)

def enc : Nat → Bool → Nat → List Nat → List Nat → Nat → List Bool × Vec
  | 0, e, v, _, _, H => ([],[H-(v+bump e)])
  | _+1, e, v, [], [], H => ([],[H-(v+bump e)])
  | n+1, e, v, [], p::ps, H => goP (enc n false p [] ps H) (p-(v+bump e))
  | n+1, _, v, x::xs, [], H => goX (enc n true x xs [] H) (x-v)
  | n+1, e, v, x::xs, p::ps, H =>
    if p ≤ x then goP (enc n false p (x::xs) ps H) (p-(v+bump e))
    else goX (enc n true x xs (p::ps) H) (x-v)

def Under : Nat → List Nat → List Nat → Prop
  | 0, xs, ps => Below xs ps
  | _+1, _, [] => False
  | h+1, xs, _::ps => Under h xs ps

theorem belowLen {xs ps : List Nat} (h : Below xs ps) : ps.length = xs.length := by
  induction xs generalizing ps with
  | nil => cases ps; rfl; cases h
  | cons x xs ih => cases ps; cases h; exact congrArg Nat.succ (ih h.2)

theorem underLen {h : Nat} {xs ps : List Nat} (d : Under h xs ps) :
    ps.length = xs.length + h := by
  induction h generalizing ps with
  | zero => exact belowLen d
  | succ h ih =>
    cases ps with
    | nil => cases d
    | cons p ps => exact congrArg Nat.succ (ih d)

theorem underShift {h x : Nat} {xs ps : List Nat} (d : Under h (x::xs) ps) :
    Under (h+1) xs ps := by
  induction h generalizing ps with
  | zero => cases ps with
    | nil => cases d
    | cons p ps => exact d.2
  | succ h ih =>
    cases ps with
    | nil => cases d
    | cons p ps => exact ih (ps := ps) d

theorem climbLe {v w : Nat} {ps : List Nat} {H : Nat} (h : v ≤ w) (c : Climb w ps H) :
    Climb v ps H := by
  cases ps with
  | nil => exact Nat.le_trans h c
  | cons p ps => exact ⟨Nat.le_trans h c.1,c.2⟩

theorem underBack {h x : Nat} {xs ps : List Nat} {H : Nat} (d : Under (h+1) xs ps)
    (c : Climb (x+1) ps H) : Under h (x::xs) ps := by
  induction h generalizing ps with
  | zero => cases ps with
    | nil => cases d
    | cons p ps => exact ⟨c.1,d⟩
  | succ h ih =>
    cases ps with
    | nil => cases d
    | cons p ps => exact ih (ps := ps) d (climbLe c.1 c.2)

def Merged (z : List Bool × Vec) (e : Bool) (v u h : Nat) (xs ps : List Nat) (H : Nat) : Prop :=
  IsWord z.1 u h ∧ z.2.length = z.1.length+1 ∧
  outX z.1 e v z.2 = xs ∧ outP z.1 e v z.2 = ps ∧ outH z.1 e v z.2 = H

theorem gapBack {v p : Nat} (e : Bool) (h : v+bump e ≤ p) : v+(p-(v+bump e))+bump e = p := by
  rw [Nat.add_right_comm,rejoin h]

theorem mergedP {z : List Bool × Vec} {e : Bool} {v u h p H : Nat} {xs ps : List Nat}
    (k : v+bump e ≤ p) (m : Merged z false p u h xs ps H) :
    Merged (goP z (p-(v+bump e))) e v u (h+1) xs (p::ps) H := by
  obtain ⟨a,b,c,d,f⟩ := m
  have g := gapBack e k
  refine ⟨⟨h,rfl,a⟩,congrArg Nat.succ b,?_,?_,?_⟩
  · change outX z.1 false (v+(p-(v+bump e))+bump e) z.2 = xs
    rw [g]; exact c
  · change (v+(p-(v+bump e))+bump e)::outP z.1 false (v+(p-(v+bump e))+bump e) z.2 = _
    rw [g,d]
  · change outH z.1 false (v+(p-(v+bump e))+bump e) z.2 = H
    rw [g]; exact f

theorem mergedX {z : List Bool × Vec} {e : Bool} {v u h x H : Nat} {xs ps : List Nat}
    (k : v ≤ x) (m : Merged z true x u (h+1) xs ps H) :
    Merged (goX z (x-v)) e v (u+1) h (x::xs) ps H := by
  obtain ⟨a,b,c,d,f⟩ := m
  have g := rejoin k
  refine ⟨⟨u,rfl,a⟩,congrArg Nat.succ b,?_,?_,?_⟩
  · change (v+(x-v))::outX z.1 true (v+(x-v)) z.2 = _
    rw [g,c]
  · change outP z.1 true (v+(x-v)) z.2 = ps
    rw [g]; exact d
  · change outH z.1 true (v+(x-v)) z.2 = H
    rw [g]; exact f

theorem mergedEnd {e : Bool} {v H : Nat} (k : v+bump e ≤ H) :
    Merged ([],[H-(v+bump e)]) e v 0 0 [] [] H :=
  ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,gapBack e k⟩

theorem encOK (n : Nat) (e : Bool) (v h : Nat) (xs ps : List Nat) (H : Nat)
    (size : n = xs.length + ps.length) (a : Rise v xs) (b : Climb (v+bump e) ps H)
    (d : Under h xs ps) : Merged (enc n e v xs ps H) e v xs.length h xs ps H := by
  induction n generalizing e v h xs ps with
  | zero =>
    cases xs with
    | cons x xs => rw [List.length_cons,Nat.succ_add] at size; cases size
    | nil => cases ps with
      | cons p ps => cases size
      | nil =>
        cases h with
        | zero => exact mergedEnd b
        | succ h => cases d
  | succ n ih =>
    cases xs with
    | nil => cases ps with
      | nil =>
        cases h with
        | zero => exact mergedEnd b
        | succ h => cases d
      | cons p ps =>
        cases h with
        | zero => cases d
        | succ h => exact mergedP b.1 (ih false p h [] ps (Nat.succ.inj size) trivial b.2 d)
    | cons x xs => cases ps with
      | nil => cases h <;> cases d
      | cons p ps =>
        by_cases k : p ≤ x
        · have eq : enc (n+1) e v (x::xs) (p::ps) H =
              goP (enc n false p (x::xs) ps H) (p-(v+bump e)) := ite_eq_left k
          rw [eq]
          cases h with
          | zero => exact (Nat.not_lt_of_ge k d.1).elim
          | succ h => exact mergedP b.1 (ih false p h (x::xs) ps (Nat.succ.inj size) ⟨k,a.2⟩ b.2 d)
        · have eq : enc (n+1) e v (x::xs) (p::ps) H =
              goX (enc n true x xs (p::ps) H) (x-v) := ite_eq_right k
          rw [eq]
          refine mergedX a.1 (ih true x (h+1) xs (p::ps) ?_ a.2 ⟨Nat.lt_of_not_le k,b.2⟩ (underShift d))
          rw [List.length_cons,Nat.succ_add] at size
          exact Nat.succ.inj size

theorem outGood (w : List Bool) (e : Bool) (v u h : Nat) (g : Vec) (dy : IsWord w u h) :
    (outX w e v g).length = u ∧ Rise v (outX w e v g) ∧
    Climb (v+bump e) (outP w e v g) (outH w e v g) ∧ Under h (outX w e v g) (outP w e v g) := by
  induction w generalizing e v u h g with
  | nil =>
    obtain ⟨a,b⟩ := dy; cases a; cases b
    refine ⟨rfl,trivial,?_,trivial⟩
    change v+bump e ≤ v+hd g+bump e
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  | cons b w ih =>
    cases b with
    | true =>
      obtain ⟨u',t,dy⟩ := dy; cases t
      obtain ⟨p,q,s,z⟩ := ih true (v+hd g) u' (h+1) (tl g) dy
      refine ⟨congrArg Nat.succ p,⟨Nat.le_add_right _ _,q⟩,climbLe ?_ s,underBack z s⟩
      cases e
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
      · exact Nat.add_le_add_right (Nat.le_add_right _ _) _
    | false =>
      obtain ⟨h',t,dy⟩ := dy; cases t
      obtain ⟨p,q,s,z⟩ := ih false (v+hd g+bump e) u h' (tl g) dy
      refine ⟨p,?_,⟨Nat.add_le_add_right (Nat.le_add_right _ _) _,s⟩,z⟩
      change Rise v (outX w false (v+hd g+bump e) (tl g))
      generalize outX w false (v+hd g+bump e) (tl g) = xs at q
      cases xs with
      | nil => trivial
      | cons x xs => exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right v (hd g))
          (Nat.le_add_right _ _)) q.1,q.2⟩

theorem gapFwd (v a : Nat) (e : Bool) : v+a+bump e-(v+bump e) = a := by
  rw [Nat.add_right_comm,WidthFour.drop]

theorem encOut (w : List Bool) (e : Bool) (v u h : Nat) (g : Vec) (dy : IsWord w u h)
    (len : g.length = w.length+1) :
    enc w.length e v (outX w e v g) (outP w e v g) (outH w e v g) = (w,g) := by
  induction w generalizing e v u h g with
  | nil =>
    cases g with
    | nil => cases len
    | cons a g => cases g with
      | cons b g => exact (nz _ (Nat.succ.inj len)).elim
      | nil =>
        change ([],[v+a+bump e-(v+bump e)]) = _
        rw [gapFwd]
  | cons b w ih =>
    cases g with
    | nil => cases len
    | cons a g =>
      have len' := Nat.succ.inj len
      cases b with
      | true =>
        obtain ⟨u',t,dy⟩ := dy; cases t
        have r := ih true (v+a) u' (h+1) g dy len'
        have s := (outGood w true (v+a) u' (h+1) g dy).2.2.1
        have done : goX (enc w.length true (v+a) (outX w true (v+a) g) (outP w true (v+a) g)
            (outH w true (v+a) g)) (v+a-v) = (true::w,a::g) := by rw [r,WidthFour.drop]; rfl
        change enc (w.length+1) e v ((v+a)::outX w true (v+a) g) (outP w true (v+a) g)
          (outH w true (v+a) g) = _
        generalize outP w true (v+a) g = ps at r s done
        cases ps with
        | nil => exact done
        | cons p ps => exact (ite_eq_right (Nat.not_le_of_lt s.1)).trans done
      | false =>
        obtain ⟨h',t,dy⟩ := dy; cases t
        have r := ih false (v+a+bump e) u h' g dy len'
        have s := (outGood w false (v+a+bump e) u h' g dy).2.1
        have done : goP (enc w.length false (v+a+bump e) (outX w false (v+a+bump e) g)
            (outP w false (v+a+bump e) g) (outH w false (v+a+bump e) g)) (v+a+bump e-(v+bump e)) =
            (false::w,a::g) := by rw [r,gapFwd]; rfl
        change enc (w.length+1) e v (outX w false (v+a+bump e) g)
          ((v+a+bump e)::outP w false (v+a+bump e) g) (outH w false (v+a+bump e) g) = _
        generalize outX w false (v+a+bump e) g = xs at r s done
        cases xs with
        | nil => exact done
        | cons x xs => exact (ite_eq_left s.1).trans done

#print axioms encOK
#print axioms outGood
#print axioms encOut
end Narayana
