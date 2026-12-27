import Narayana.Geometry

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def flow : Vec → List (Nat × Nat) → Wt
  | _, [] => zeroW
  | g, x::xs => add (times (hd g) ⟨1,x.1,x.2⟩) (flow (tl g) xs)

def rem (w : List Bool) (e : Bool) (h l c : Nat) (g : Vec) : Wt :=
  add (baseOf w e h l c) (flow g (dirsOf w h l c))

theorem shuffle (a b c d : Wt) : add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [plusA,plusA,plusX b c d]

theorem remX (w : List Bool) (e : Bool) (h l c : Nat) (g : Vec) :
    rem (true::w) e h l c g = add (add (riseW e h l) (times (hd g) ⟨1,h,l⟩))
      (rem w true (h+1) l c (tl g)) := shuffle _ _ _ _
theorem remS (w : List Bool) (e : Bool) (h l : Nat) (g : Vec) :
    rem (false::w) e (h+1) l 0 g = add (times (hd g) ⟨1,h+1,l⟩) (rem w false h (l+1) h (tl g)) :=
  plusX _ _ _
theorem remP (w : List Bool) (e : Bool) (h l c : Nat) (g : Vec) :
    rem (false::w) e (h+1) l (c+1) g = add (times (hd g) ⟨1,h+1,l⟩) (rem w false h l c (tl g)) :=
  plusX _ _ _

theorem heightW (w : List Bool) (e : Bool) (v u h l c : Nat) (g : Vec) (dy : IsWord w u h) :
    outH w e v g = v + bump e + (rem w e h l c g).d := by
  induction w generalizing e v u h l c g with
  | nil =>
    change v+hd g+bump e = v+bump e+(0+(hd g*1+0))
    exact (by nring [v,hd g,bump e])
  | cons b w ih =>
    cases b with
    | true =>
      obtain ⟨u',t,dy⟩ := dy; cases t
      rw [remX]
      refine (ih true (v+hd g) u' (h+1) l c (tl g) dy).trans ?_
      generalize (rem w true (h+1) l c (tl g)) = W
      cases e
      · change v+hd g+1+W.d = v+0+(1+hd g*1+W.d)
        nring [v,hd g,W.d]
      · change v+hd g+1+W.d = v+1+(0+hd g*1+W.d)
        nring [v,hd g,W.d]
    | false =>
      obtain ⟨h',t,dy⟩ := dy; cases t
      cases c with
      | zero =>
        rw [remS]
        refine (ih false (v+hd g+bump e) u h' (l+1) h' (tl g) dy).trans ?_
        generalize (rem w false h' (l+1) h' (tl g)) = W
        change v+hd g+bump e+0+W.d = v+bump e+(hd g*1+W.d)
        nring [v,hd g,bump e,W.d]
      | succ c =>
        rw [remP]
        refine (ih false (v+hd g+bump e) u h' l c (tl g) dy).trans ?_
        generalize (rem w false h' l c (tl g)) = W
        change v+hd g+bump e+0+W.d = v+bump e+(hd g*1+W.d)
        nring [v,hd g,bump e,W.d]

def pot (Q : List Nat) (u : Nat) : Nat := Q.foldr (fun q n => (u-(q+1))+n) 0
def Low (Q : List Nat) (u : Nat) : Prop := ∀ q, q ∈ Q → q+1 ≤ u

theorem potShift {Q : List Nat} {u : Nat} (h : Low Q u) (t : Nat) :
    pot Q (u+t) = pot Q u + Q.length*t := by
  induction Q with
  | nil => exact ((Nat.zero_add _).trans (Nat.zero_mul t)).symm
  | cons q Q ih =>
    change (u+t-(q+1)) + pot Q (u+t) = (u-(q+1)) + pot Q u + (Q.length+1)*t
    rw [ih (fun a m => h a (.tail _ m))]
    obtain ⟨k,hk⟩ := Nat.le.dest (h q (.head _))
    rw [← hk,Nat.add_assoc,WidthFour.drop,WidthFour.drop]
    generalize pot Q (q+1+k) = p
    nring [k,t,p,Q.length]

theorem potSnoc (Q : List Nat) (a u : Nat) : pot (Q ++ [a]) u = pot Q u + (u-(a+1)) := by
  induction Q with
  | nil => exact (Nat.zero_add _).symm
  | cons q Q ih =>
    change (u-(q+1)) + pot (Q ++ [a]) u = _
    rw [ih,← Nat.add_assoc]; rfl
theorem snocCat (Q : List Nat) (a : Nat) (xs : List Nat) : Q ++ a::xs = (Q ++ [a]) ++ xs := by
  induction Q with
  | nil => rfl
  | cons q Q ih => exact congrArg (List.cons q) ih
theorem snocLen (Q : List Nat) (a : Nat) : (Q ++ [a]).length = Q.length+1 := by
  induction Q with
  | nil => rfl
  | cons q Q ih => exact congrArg Nat.succ ih

theorem lowUp {Q : List Nat} {u v : Nat} (h : Low Q u) (k : u ≤ v) : Low Q v :=
  fun q m => Nat.le_trans (h q m) k
theorem lowSnoc {Q : List Nat} {a u : Nat} (h : Low Q u) (k : a+1 ≤ u) : Low (Q ++ [a]) u := by
  intro q m
  cases mcat.mp m with
  | inl m => exact h q m
  | inr m => rw [msing m]; exact k

theorem skipW (w : List Bool) (e : Bool) (v u l c : Nat) (g : Vec) (Q : List Nat)
    (dy : IsWord w u Q.length) (low : Low Q (v+bump e)) :
    skipSum (Q ++ outX w e v g) (outP w e v g) = pot Q (v+bump e) + (rem w e Q.length l c g).a := by
  induction w generalizing e v u l c g Q with
  | nil =>
    obtain ⟨_,z⟩ := dy
    cases Q with
    | nil => rfl
    | cons q Q => cases z
  | cons b w ih =>
    cases b with
    | true =>
      obtain ⟨u',t,dy⟩ := dy
      rw [remX]
      change skipSum (Q ++ (v+hd g)::outX w true (v+hd g) (tl g)) (outP w true (v+hd g) (tl g)) = _
      rw [snocCat]
      have k : Low (Q ++ [v+hd g]) (v+hd g+bump true) :=
        lowSnoc (lowUp low (by
          cases e
          · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
          · exact Nat.add_le_add_right (Nat.le_add_right _ _) _)) (Nat.le_refl _)
      have r := ih true (v+hd g) u' l c (tl g) (Q ++ [v+hd g]) (by rw [snocLen]; exact dy) k
      rw [r,potSnoc,snocLen]
      generalize rem w true (Q.length+1) l c (tl g) = W
      have z : v+hd g+bump true-(v+hd g+1) = 0 := Nat.sub_self _
      rw [z]
      cases e
      · have s := potShift low (hd g+1)
        have eq : v+bump false+(hd g+1) = v+hd g+bump true := by
          change v+0+(hd g+1) = v+hd g+1; nring [v,hd g]
        rw [eq] at s
        rw [s]
        change pot Q (v+0) + Q.length*(hd g+1) + 0 + W.a = pot Q (v+0) + (Q.length+hd g*Q.length+W.a)
        generalize pot Q (v+0) = p
        nring [p,Q.length,hd g,W.a]
      · have s := potShift low (hd g)
        have eq : v+bump true+hd g = v+hd g+bump true := by
          change v+1+hd g = v+hd g+1; nring [v,hd g]
        rw [eq] at s
        rw [s]
        change pot Q (v+1) + Q.length*hd g + 0 + W.a = pot Q (v+1) + (0+hd g*Q.length+W.a)
        generalize pot Q (v+1) = p
        nring [p,Q.length,hd g,W.a]
    | false =>
      obtain ⟨h',t,dy⟩ := dy
      cases Q with
      | nil => cases t
      | cons q Q =>
        cases Nat.succ.inj t
        have s := potShift low (hd g)
        have eq : v+bump e+hd g = v+hd g+bump e := Nat.add_right_comm _ _ _
        rw [eq] at s
        have low' : Low Q (v+hd g+bump e+bump false) := by
          intro a m
          change a+1 ≤ v+hd g+bump e
          rw [← eq]
          exact Nat.le_trans (low a (.tail _ m)) (Nat.le_add_right _ _)
        change (v+hd g+bump e-(q+1)) + skipSum (Q ++ outX w false (v+hd g+bump e) (tl g))
          (outP w false (v+hd g+bump e) (tl g)) = _
        change (v+hd g+bump e-(q+1)) + pot Q (v+hd g+bump e) = _ at s
        cases c with
        | zero =>
          rw [ih false (v+hd g+bump e) u (l+1) Q.length (tl g) Q dy low',List.length_cons,remS]
          change _ + (pot Q (v+hd g+bump e) + _) = _
          rw [← Nat.add_assoc,s]
          exact Nat.add_assoc _ _ _ |>.trans (congrArg (_ + ·) (congrArg (· + _) (Nat.mul_comm _ _)))
        | succ c =>
          rw [ih false (v+hd g+bump e) u l c (tl g) Q dy low',List.length_cons,remP]
          change _ + (pot Q (v+hd g+bump e) + _) = _
          rw [← Nat.add_assoc,s]
          exact Nat.add_assoc _ _ _ |>.trans (congrArg (_ + ·) (congrArg (· + _) (Nat.mul_comm _ _)))

theorem belowHigh {p : Nat} {xs : List Nat} (h : Rise p xs) :
    below p xs = 0 ∧ above p xs = xs.length := by
  suffices ∀ v, p ≤ v → Rise v xs → below p xs = 0 ∧ above p xs = xs.length from
    this p (Nat.le_refl _) h
  induction xs with
  | nil => intro _ _ _; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    intro v hv r
    have px := Nat.le_trans hv r.1
    have k := ih (by
      obtain ⟨a,b⟩ := h
      cases xs with
      | nil => trivial
      | cons y ys => exact ⟨Nat.le_trans a b.1,b.2⟩) x px r.2
    change (if x < p then below p xs+1 else below p xs) = 0 ∧
      (if x < p then above p xs else above p xs+1) = _
    rw [ite_eq_right (Nat.not_lt_of_ge px),ite_eq_right (Nat.not_lt_of_ge px),k.1,k.2]
    exact ⟨rfl,rfl⟩

theorem arcW (X : List Nat) (H : Nat) (w : List Bool) (e : Bool) (v u h l c j : Nat) (g : Vec)
    (dy : IsWord w u h) (ch : c ≤ h) (hH : outH w e v g = H)
    (split : ∀ p, v+bump e ≤ p → below p X = j+h+below p (outX w e v g) ∧
      above p X = above p (outX w e v g)) :
    arcs X H (outP w e v g) j (j+c) + l*(rem w e h l c g).d + l*u = (rem w e h l c g).b := by
  induction w generalizing e v u h l c j g with
  | nil =>
    obtain ⟨a,b⟩ := dy; cases a; cases b
    change 0+l*(0+(hd g*1+0))+l*0 = 0+(hd g*l+0)
    nring [l,hd g]
  | cons b w ih =>
    cases b with
    | true =>
      obtain ⟨u',t,dy⟩ := dy; cases t
      rw [remX]
      have r := ih true (v+hd g) u' (h+1) l c j (tl g) dy (Nat.le_succ_of_le ch) hH (by
        intro p hp
        have up : v+bump e ≤ p := by
          refine Nat.le_trans ?_ hp
          cases e
          · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
          · exact Nat.add_le_add_right (Nat.le_add_right _ _) _
        obtain ⟨a,b⟩ := split p up
        have lt : v+hd g < p := hp
        change below p X = j+h+(if v+hd g < p then below p (outX w true (v+hd g) (tl g))+1 else _) at a
        change above p X = (if v+hd g < p then above p (outX w true (v+hd g) (tl g)) else _) at b
        rw [ite_eq_left lt] at a b
        refine ⟨a.trans ?_,b⟩
        generalize below p (outX w true (v+hd g) (tl g)) = z
        nring [j,h,z])
      change arcs X H (outP w true (v+hd g) (tl g)) j (j+c) + _ + _ = _
      generalize arcs X H (outP w true (v+hd g) (tl g)) j (j+c) = A at r ⊢
      generalize rem w true (h+1) l c (tl g) = W at r ⊢
      cases e
      · change A+l*(1+hd g*1+W.d)+l*(u'+1) = l+l+hd g*l+W.b
        rw [← r]
        nring [A,l,hd g,W.d,u']
      · change A+l*(0+hd g*1+W.d)+l*(u'+1) = l+hd g*l+W.b
        rw [← r]
        nring [A,l,hd g,W.d,u']
    | false =>
      obtain ⟨h',t,dy⟩ := dy; cases t
      have pk : v+bump e ≤ v+hd g+bump e := Nat.add_le_add_right (Nat.le_add_right _ _) _
      have og := outGood w false (v+hd g+bump e) u h' (tl g) dy
      have hx := belowHigh og.2.1
      have sp := split (v+hd g+bump e) pk
      change below (v+hd g+bump e) X = j+(h'+1)+below (v+hd g+bump e) (outX w false (v+hd g+bump e) (tl g)) ∧
        above (v+hd g+bump e) X = above (v+hd g+bump e) (outX w false (v+hd g+bump e) (tl g)) at sp
      rw [hx.1,hx.2,og.1] at sp
      have later : ∀ p, v+hd g+bump e+bump false ≤ p →
          below p X = j+1+h'+below p (outX w false (v+hd g+bump e) (tl g)) ∧
          above p X = above p (outX w false (v+hd g+bump e) (tl g)) := by
        intro p hp
        obtain ⟨a,b⟩ := split p (Nat.le_trans pk hp)
        refine ⟨a.trans ?_,b⟩
        change j+(h'+1)+below p (outX w false (v+hd g+bump e) (tl g)) = _
        generalize below p (outX w false (v+hd g+bump e) (tl g)) = z
        nring [j,h',z]
      change (if j = j+c then (H-(v+hd g+bump e)) + above (v+hd g+bump e) X +
        arcs X H (outP w false (v+hd g+bump e) (tl g)) (j+1) (below (v+hd g+bump e) X)
        else arcs X H (outP w false (v+hd g+bump e) (tl g)) (j+1) (j+c)) + _ + _ = _
      cases c with
      | zero =>
        rw [ite_eq_left (show j = j+0 from rfl),sp.1,sp.2,remS]
        have r := ih false (v+hd g+bump e) u h' (l+1) h' (j+1) (tl g) dy (Nat.le_refl _) hH later
        have hd1 := heightW w false (v+hd g+bump e) u h' (l+1) h' (tl g) dy
        have hH' : outH w false (v+hd g+bump e) (tl g) = H := hH
        rw [hH'] at hd1
        have eq : j+(h'+1)+0 = j+1+h' := by nring [j,h']
        rw [eq]
        generalize arcs X H (outP w false (v+hd g+bump e) (tl g)) (j+1) (j+1+h') = A at r ⊢
        generalize rem w false h' (l+1) h' (tl g) = W at r hd1 ⊢
        have dif : H-(v+hd g+bump e) = W.d := by rw [hd1]; exact WidthFour.drop _ _
        rw [dif]
        change W.d+u+A+l*(hd g*1+W.d)+l*u = hd g*l+W.b
        rw [← r]
        nring [W.d,u,A,l,hd g]
      | succ c =>
        rw [ite_eq_right (fun t : j = j+(c+1) => Nat.lt_irrefl j (Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (Nat.zero_lt_succ c)) (Nat.le_of_eq t.symm))),remP]
        have r := ih false (v+hd g+bump e) u h' l c (j+1) (tl g) dy (Nat.le_of_succ_le_succ ch) hH later
        have eq : j+(c+1) = j+1+c := by nring [j,c]
        rw [eq]
        generalize arcs X H (outP w false (v+hd g+bump e) (tl g)) (j+1) (j+1+c) = A at r ⊢
        generalize rem w false h' l c (tl g) = W at r ⊢
        change A+l*(hd g*1+W.d)+l*u = hd g*l+W.b
        rw [← r]
        nring [W.d,u,A,l,hd g]

theorem weightsAffine {r : Nat} {w : List Bool} (g : Vec) (dy : IsWord w r 0) :
    let W := rem w true 0 0 0 g
    outH w true 0 g = W.d+1 ∧ skipSum (outX w true 0 g) (outP w true 0 g) = W.a ∧
    arcs (outX w true 0 g) (W.d+1) (outP w true 0 g) 0 0 = W.b := by
  have a := heightW w true 0 r 0 0 0 g dy
  have a' : outH w true 0 g = (rem w true 0 0 0 g).d+1 := by
    rw [a]; exact Nat.add_comm _ _
  refine ⟨a',?_,?_⟩
  · refine (skipW w true 0 r 0 0 g [] dy (fun _ m => by cases m)).trans ?_
    exact Nat.zero_add _
  · have b := arcW (outX w true 0 g) _ w true 0 r 0 0 0 0 g dy (Nat.le_refl _) a'
      (fun p _ => ⟨(Nat.zero_add _).symm,rfl⟩)
    rw [Nat.zero_mul,Nat.zero_mul] at b
    exact b

#print axioms heightW
#print axioms skipW
#print axioms arcW
#print axioms weightsAffine
end Narayana
