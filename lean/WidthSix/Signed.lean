import WidthSix.Sum
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Product := Bool × Row
def polarity (p n : Bool) := if n then !p else p
def monomials (p : Bool) (c : Product) : List W :=
  bindL (masks c.2.extra) (fun s =>
    if odd s = polarity p c.1 then [add c.2.base (selected c.2.extra s)] else [])
def expand (p : Bool) (cs : List Product) := bindL cs (monomials p)
def evalProduct (p : Bool) (c : Product) :=
  let a := pair false c.2.extra
  mono false c.2.base * (if polarity p c.1 then a.2 else a.1)
def evalSum (p : Bool) (cs : List Product) := total cs (evalProduct p)
def powerSum (us : List W) := total us (fun u => cap ^ index u)
def terms (cs : List Product) := total cs (fun c => 2^c.2.extra.length)
def coefficient (us : List W) (u : W) := total us (fun v => if v = u then 1 else 0)

theorem totalLe {A : Type} (xs : List A) {f g : A → Nat} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem expansionBound (p : Bool) (cs : List Product) :
    (expand p cs).length ≤ terms cs := by
  rw [← totOne,expand,totBind]
  apply totalLe
  intro c
  rw [monomials,totBind,← maskCount]
  apply totalLe
  intro s
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem expansionSmall {p : Bool} {cs : List Product}
    (h : every cs (fun c => smallRow c.2) = true)
    {v : W} (m : v ∈ expand p cs) : Small v := by
  obtain ⟨c,hc,mc⟩ := mbind.mp m
  obtain ⟨s,_,ms⟩ := mbind.mp mc
  have e : Small (add c.2.base (maxSel c.2.extra)) := by
    unfold Small; exact of_decide_eq_true (eAll h hc)
  have z := addWithin c.2.base (selWithin c.2.extra s)
  split at ms
  · rw [msing ms]
    exact ⟨Nat.lt_of_le_of_lt z.1 e.1,Nat.lt_of_le_of_lt z.2.1 e.2.1,
      Nat.lt_of_le_of_lt z.2.2 e.2.2⟩
  · cases ms

theorem powerProduct (p : Bool) (c : Product) :
    powerSum (monomials p c) = evalProduct p c := by
  rw [powerSum,monomials,totBind]
  let o := polarity p c.1
  have e : evalProduct p c =
      mono false c.2.base * total (masks c.2.extra) (term false o c.2.extra) := by
    change mono false c.2.base * (if o then _ else _) = _
    cases o
    · exact congrArg (_ * ·) (pairFormula false c.2.extra).1.symm
    · exact congrArg (_ * ·) (pairFormula false c.2.extra).2.symm
  rw [e,← totScale]
  apply totEq
  intro s _
  unfold term
  dsimp only [o]
  by_cases d : odd s = polarity p c.1
  · rw [ite_eq_left d,ite_eq_left d]
    exact monoPlus false _ _
  · rw [ite_eq_right d,ite_eq_right d]; rfl

theorem powerExpand (p : Bool) (cs : List Product) :
    powerSum (expand p cs) = evalSum p cs := by
  rw [powerSum,expand,totBind]
  apply totEq
  intro c _
  exact powerProduct _ _

theorem crossDigits {xs ys : List W} (hx : xs.length < cap) (hy : ys.length < cap)
    (e : powerSum xs = powerSum ys) (k : Nat) :
    digit xs index k = digit ys index k := by
  have aux : ∀ i, high xs index i = high ys index i := by
    intro i
    induction i with
    | zero =>
      have z (us : List W) : high us index 0 = powerSum us := by
        apply totEq; intro u _
        exact ite_eq_left (Nat.zero_le _)
      rw [z,e,z]
    | succ i ih =>
      rw [highStep,highStep ys] at ih
      exact (radix (Nat.lt_of_le_of_lt (digitLt xs index i) hx)
        (Nat.lt_of_le_of_lt (digitLt ys index i) hy) ih).2
  have t := aux k
  rw [highStep,highStep ys] at t
  exact (radix (Nat.lt_of_le_of_lt (digitLt xs index k) hx)
    (Nat.lt_of_le_of_lt (digitLt ys index k) hy) t).1

theorem crossCoeffs {xs ys : List W} (hx : xs.length < cap) (hy : ys.length < cap)
    (sx : ∀ v, v ∈ xs → Small v) (sy : ∀ v, v ∈ ys → Small v)
    (e : powerSum xs = powerSum ys) (u : W) : coefficient xs u = coefficient ys u := by
  by_cases h : u.d < 23 ∧ u.a < 44 ∧ u.b < 44
  · have eq (us : List W) (s : ∀ v, v ∈ us → Small v) :
        coefficient us u = digit us index (index u) := by
      apply totEq
      intro v hv
      unfold bitAt
      by_cases r : v = u
      · cases r; rw [ite_eq_left rfl,ite_eq_left rfl]
      · rw [ite_eq_right r,ite_eq_right (fun t => r (indexInj (s _ hv) h t))]
    rw [eq xs sx,eq ys sy]
    exact crossDigits hx hy e _
  · have z (us : List W) (s : ∀ v, v ∈ us → Small v) : coefficient us u = 0 := by
      apply totOff; intro v hv
      exact ite_eq_right (fun d : v = u => h (d ▸ s v hv))
    rw [z xs sx,z ys sy]

#print axioms powerExpand
#print axioms crossCoeffs
end WidthSix
