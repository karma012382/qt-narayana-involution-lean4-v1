import WidthSix.Masks
import WidthFour.Summation
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def term (p o : Bool) (js : List Nat) (s : Bits) :=
  if odd s = o then mono p (selected js s) else 0

theorem termOn (p o : Bool) (j : Nat) (js : List Nat) (s : Bits) :
    term p o (j::js) (true::s) = mono p (slot j) * term p (!o) js s := by
  change (if (!odd s) = o then mono p (add (slot j) (selected js s)) else 0) = _
  unfold term
  rw [monoPlus]
  cases odd s <;> cases o <;> rfl

theorem splitSum (p o : Bool) (j : Nat) (js : List Nat) :
    total (masks (j::js)) (term p o (j::js)) =
    total (masks js) (term p o js) + mono p (slot j) * total (masks js) (term p (!o) js) := by
  rw [maskTotal, ← totScale]
  apply WidthFour.pairCongr
  · rfl
  · exact totEq _ (fun s _ => termOn p o j js s)

theorem pairFormula (p : Bool) (js : List Nat) :
    total (masks js) (term p false js) = (pair p js).1 ∧
    total (masks js) (term p true js) = (pair p js).2 := by
  induction js with
  | nil => cases p <;> exact ⟨rfl,rfl⟩
  | cons j js ih =>
    constructor
    · rw [splitSum]; exact WidthFour.pairCongr ih.1 (congrArg (_ * ·) ih.2)
    · rw [splitSum]; exact WidthFour.pairCongr ih.2 (congrArg (_ * ·) ih.1)

def expo (p : Bool) (x : Atom) := index (turn p (label x))
theorem leaf (p : Bool) (r : Row) (s : Bits) :
    cap ^ expo p ⟨r,s⟩ = mono p r.base * term p false r.extra s +
                         mono (!p) r.base * term (!p) true r.extra s := by
  change mono p (turn (odd s) (add r.base (selected r.extra s))) = _
  unfold term
  cases odd s with
  | false => exact monoPlus _ _ _
  | true =>
    rw [ite_eq_right (show true ≠ false by decide), Nat.mul_zero,Nat.zero_add]
    cases p
    · exact monoPlus true _ _
    · exact monoPlus false _ _

theorem rowFormula (p : Bool) (r : Row) :
    total (block r) (fun x => cap ^ expo p x) = packRow p r := by
  rw [blockTotal]
  unfold packRow
  rw [← (pairFormula p r.extra).1,← (pairFormula (!p) r.extra).2,
    ← totScale,← totScale,← totPlus]
  exact totEq _ (fun s _ => leaf p r s)

theorem packFormula (p : Bool) :
    total atoms (fun x => cap ^ expo p x) = pack p rows := by
  rw [atoms,totBind]
  exact totEq rows (g := packRow p) (fun r _ => rowFormula p r)

def fibre (k : W) (xs : List Atom) :=
  xs.foldr (fun x ys => if label x = k then x::ys else ys) []
def bucket (k : W) := fibre k atoms

theorem fibreMem {k : W} {xs : List Atom} {x : Atom} :
    x ∈ fibre k xs ↔ x ∈ xs ∧ label x = k := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a xs ih =>
    change x ∈ (if label a = k then a::fibre k xs else fibre k xs) ↔ _
    by_cases e : label a = k
    · rw [ite_eq_left e]
      constructor
      · intro h
        cases mcons h with
        | inl h => cases h; exact ⟨.head _,e⟩
        | inr h => exact ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · rintro ⟨h,u⟩
        cases mcons h with
        | inl h => cases h; exact .head _
        | inr h => exact .tail _ (ih.mpr ⟨h,u⟩)
    · rw [ite_eq_right e]
      constructor
      · intro h; exact ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
      · rintro ⟨h,u⟩
        cases mcons h with
        | inl h => cases h; exact (e u).elim
        | inr h => exact ih.mpr ⟨h,u⟩

theorem fibreUnique (k : W) {xs : List Atom} (u : Unique xs) : Unique (fibre k xs) := by
  induction u with
  | nil => exact .nil
  | @cons x xs h _ ih =>
    change Unique (if label x = k then x::fibre k xs else fibre k xs)
    split
    · exact .cons (fun m => h (fibreMem.mp m).1) ih
    · exact ih

theorem fibreLength (k : W) (xs : List Atom) :
    (fibre k xs).length = total xs (fun x => if label x = k then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if label a = k then a::fibre k xs else fibre k xs).length = _
    rw [tot]
    by_cases h : label a = k
    · rw [ite_eq_left h,ite_eq_left h,List.length_cons,ih,Nat.add_comm]
    · rw [ite_eq_right h,ite_eq_right h,Nat.zero_add,ih]

theorem bucketDigit {k : W} (hk : Small k) (p : Bool) :
    (bucket (turn p k)).length = digit atoms (expo p) (index k) := by
  rw [bucket,fibreLength]
  apply totEq
  intro x hx
  have h := labelSmall (inAtoms.mp hx)
  have e : Small (turn p (label x)) := by cases p; exact h; exact flipSmall h
  unfold bitAt expo
  by_cases u : label x = turn p k
  · rw [ite_eq_left u,u,turn_turn,ite_eq_left rfl]
  · rw [ite_eq_right u,ite_eq_right]
    intro t
    exact u ((turn_turn p (label x)).symm.trans (congrArg (turn p) (indexInj e hk t)))

theorem balance {k : W} (hk : Small k) : (bucket k).length = (bucket (flip k)).length := by
  refine (bucketDigit hk false).trans (Eq.trans ?_ (bucketDigit hk true).symm)
  apply digitsEqual
  · rw [cardinality]; decide
  · rw [packFormula,packFormula,packed]

#print axioms balance
#print axioms fibreUnique
end WidthSix
