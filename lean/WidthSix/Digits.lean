import WidthSix.Weight
import WidthSix.Lists
import WidthFour.NatTools
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open WidthFour
variable {A : Type}
theorem radix {a b c d k : Nat} (ha : a < k) (hb : b < k)
    (h : a + k*c = b + k*d) : a = b ∧ c = d := by
  have aux : ∀ {i j u v : Nat}, i < k → u < v → i + k*u < j + k*v := by
    intro i j u v hi huv
    have e := Nat.add_lt_add_right hi (k*u)
    rw [Nat.add_comm k, ← Nat.mul_succ] at e
    exact Nat.lt_of_lt_of_le e (Nat.le_trans (Nat.mul_le_mul_left k huv) (Nat.le_add_left _ _))
  have e : c = d := by
    by_cases eq : c = d
    · exact eq
    cases Nat.lt_or_gt_of_ne eq with
    | inl lt => exact (Nat.ne_of_lt (aux ha lt) h).elim
    | inr lt => exact (Nat.ne_of_lt (aux hb lt) h.symm).elim
  rw [e] at h
  exact ⟨cancel h,e⟩

def Small (u : W) := u.d < 23 ∧ u.a < 44 ∧ u.b < 44
theorem flipSmall {u : W} (h : Small u) : Small (flip u) := ⟨h.1,h.2.2,h.2.1⟩
theorem indexInj {u v : W} (hu : Small u) (hv : Small v) (e : index u = index v) : u = v := by
  obtain ⟨ed,t⟩ := radix hu.1 hv.1 e
  obtain ⟨ea,eb⟩ := radix hu.2.1 hv.2.1 t
  exact congrArg (fun n => W.mk n u.a u.b) ed |>.trans
    ((congrArg (fun n => W.mk v.d n u.b) ea).trans (congrArg (W.mk v.d v.a) eb))

theorem powPlus (a b c : Nat) : a ^ (b+c) = a^b * a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih =>
    change a ^ ((b+c)+1) = _
    rw [Nat.pow_succ a (b+c),ih,Nat.pow_succ a c,mulAssoc]
where
  mulAssoc (x y z : Nat) : x*(y*z) = x*y*z := by
    induction z with
    | zero => rfl
    | succ z ih => rw [Nat.mul_succ,Nat.mul_add,ih,Nat.mul_succ]

theorem indexPlus (u v : W) : index (add u v) = index u + index v := by
  unfold index add
  dsimp only
  rw [Nat.mul_add 44, Nat.add_assoc u.a, Nat.add_left_comm v.a,
    ← Nat.add_assoc u.a, Nat.mul_add 23, Nat.add_assoc u.d, Nat.add_left_comm v.d,Nat.add_assoc]

theorem monoPlus (p : Bool) (u v : W) : mono p (add u v) = mono p u * mono p v := by
  unfold mono
  rw [turn_add,indexPlus,powPlus]

def tailPower (e k : Nat) := if k ≤ e then cap ^ (e-k) else 0
def bitAt (e k : Nat) := if e = k then 1 else 0
def digit (xs : List A) (f : A → Nat) (k : Nat) := total xs (fun x => bitAt (f x) k)
def high (xs : List A) (f : A → Nat) (k : Nat) := total xs (fun x => tailPower (f x) k)

theorem tp (e k : Nat) : tailPower e k = bitAt e k + cap*tailPower e (k+1) := by
  unfold tailPower bitAt
  by_cases he : k ≤ e
  · rw [ite_eq_left he]
    cases Nat.eq_or_lt_of_le he with
    | inl h =>
      cases h
      rw [ite_eq_left rfl,ite_eq_right (Nat.not_succ_le_self _),Nat.sub_self]
      rfl
    | inr h =>
      rw [ite_eq_right (Ne.symm (Nat.ne_of_lt h)),ite_eq_left (show k+1 ≤ e from h),Nat.zero_add]
      obtain ⟨d,hd⟩ := Nat.le.dest h
      rw [← hd,drop (k+1),Nat.succ_add, ← Nat.add_succ,drop, Nat.pow_succ,Nat.mul_comm]
  · rw [ite_eq_right he,ite_eq_right (fun t => he (Nat.le_of_eq t.symm)),
        ite_eq_right (fun h : k+1 ≤ e => he (Nat.le_of_lt h))]
    rfl

theorem digitLt (xs : List A) (f : A → Nat) (k : Nat) : digit xs f k ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change bitAt (f x) k + digit xs f k ≤ xs.length + 1
    rw [Nat.add_comm]
    apply Nat.add_le_add ih
    unfold bitAt
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

theorem highStep (xs : List A) (f : A → Nat) (k : Nat) :
    high xs f k = digit xs f k + cap * high xs f (k+1) := by
  unfold high digit
  rw [← totScale,← totPlus]
  exact totEq xs (fun _ _ => tp _ _)

theorem digitsEqual {xs : List A} {f g : A → Nat} (h : xs.length < cap)
    (e : total xs (fun x => cap ^ f x) = total xs (fun x => cap ^ g x)) (k : Nat) :
    digit xs f k = digit xs g k := by
  have aux : ∀ i, high xs f i = high xs g i := by
    intro i
    induction i with
    | zero =>
      have z (l : A → Nat) : high xs l 0 = total xs (fun x => cap ^ l x) := by
        apply totEq; intro x _
        exact ite_eq_left (Nat.zero_le _)
      rw [z,e,z]
    | succ i ih =>
      rw [highStep,highStep xs g] at ih
      exact (radix (Nat.lt_of_le_of_lt (digitLt xs f i) h)
        (Nat.lt_of_le_of_lt (digitLt xs g i) h) ih).2
  have t := aux k
  rw [highStep,highStep xs g] at t
  exact (radix (Nat.lt_of_le_of_lt (digitLt xs f k) h)
    (Nat.lt_of_le_of_lt (digitLt xs g k) h) t).1

#print axioms monoPlus
#print axioms digitsEqual
#print axioms indexInj
end WidthSix
