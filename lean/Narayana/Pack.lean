import Narayana.Chain
import NaturalArithmetic

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

structure Radix where
  bits : Nat
  D : Nat
  S : Nat
def Radix.cap (R : Radix) : Nat := 2 ^ R.bits
def Radix.index (R : Radix) (u : Wt) : Nat := u.d + R.D * (u.a + R.S * u.b)
def Radix.mono (R : Radix) (p : Bool) (u : Wt) : Nat := R.cap ^ R.index (turn p u)
def Radix.Small (R : Radix) (u : Wt) : Prop := u.d < R.D ∧ u.a < R.S ∧ u.b < R.S

variable {A : Type} {R : Radix} {T : Table}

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

theorem flipSmall {u : Wt} (h : R.Small u) : R.Small (flip u) := ⟨h.1,h.2.2,h.2.1⟩
theorem turnSmall (p : Bool) {u : Wt} (h : R.Small u) : R.Small (turn p u) := by
  cases p
  · exact h
  · exact flipSmall h
theorem indexInj {u v : Wt} (hu : R.Small u) (hv : R.Small v) (e : R.index u = R.index v) : u = v := by
  obtain ⟨ed,t⟩ := radix hu.1 hv.1 e
  obtain ⟨ea,eb⟩ := radix hu.2.1 hv.2.1 t
  exact wEq ed ea eb

theorem powPlus (a b c : Nat) : a ^ (b+c) = a^b * a^c := by
  induction c with
  | zero => exact (Nat.mul_one _).symm
  | succ c ih =>
    change a ^ ((b+c)+1) = _
    rw [Nat.pow_succ a (b+c),ih,Nat.pow_succ a c,NatLemmas.mul_assoc]

theorem indexPlus (u v : Wt) : R.index (add u v) = R.index u + R.index v := by
  unfold Radix.index add
  dsimp only
  nring [u.d,v.d,u.a,v.a,u.b,v.b,R.D,R.S]

theorem monoPlus (p : Bool) (u v : Wt) : R.mono p (add u v) = R.mono p u * R.mono p v := by
  unfold Radix.mono
  rw [turn_add,indexPlus,powPlus]
theorem capPos : 0 < R.cap := Nat.pow_pos (Nat.zero_lt_succ 1)
theorem monoPos (p : Bool) (u : Wt) : 0 < R.mono p u := Nat.pow_pos capPos

def tailPower (R : Radix) (e k : Nat) : Nat := if k ≤ e then R.cap ^ (e-k) else 0
def bitAt (e k : Nat) : Nat := if e = k then 1 else 0
def digit (xs : List A) (f : A → Nat) (k : Nat) : Nat := total xs (fun x => bitAt (f x) k)
def high (R : Radix) (xs : List A) (f : A → Nat) (k : Nat) : Nat :=
  total xs (fun x => tailPower R (f x) k)

theorem tp (e k : Nat) : tailPower R e k = bitAt e k + R.cap*tailPower R e (k+1) := by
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
      rw [← hd,WidthFour.drop (k+1),Nat.succ_add, ← Nat.add_succ,WidthFour.drop, Nat.pow_succ,Nat.mul_comm]
  · rw [ite_eq_right he,ite_eq_right (fun t => he (Nat.le_of_eq t.symm)),
        ite_eq_right (fun h : k+1 ≤ e => he (Nat.le_of_lt h))]
    rfl

theorem digitLe (xs : List A) (f : A → Nat) (k : Nat) : digit xs f k ≤ xs.length := by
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
    high R xs f k = digit xs f k + R.cap * high R xs f (k+1) := by
  unfold high digit
  rw [← totScale,← totPlus]
  exact totEq xs (fun _ _ => tp _ _)

theorem highZero (xs : List A) (f : A → Nat) : high R xs f 0 = total xs (fun x => R.cap ^ f x) := by
  apply totEq; intro x _
  exact ite_eq_left (Nat.zero_le _)

theorem digitsEqual {xs : List A} {f g : A → Nat} (h : xs.length < R.cap)
    (e : total xs (fun x => R.cap ^ f x) = total xs (fun x => R.cap ^ g x)) (k : Nat) :
    digit xs f k = digit xs g k := by
  have aux : ∀ i, high R xs f i = high R xs g i := by
    intro i
    induction i with
    | zero => rw [highZero,e,highZero]
    | succ i ih =>
      rw [highStep,highStep xs g] at ih
      exact (radix (Nat.lt_of_le_of_lt (digitLe xs f i) h)
        (Nat.lt_of_le_of_lt (digitLe xs g i) h) ih).2
  have t := aux k
  rw [highStep,highStep xs g] at t
  exact (radix (Nat.lt_of_le_of_lt (digitLe xs f k) h)
    (Nat.lt_of_le_of_lt (digitLe xs g k) h) t).1

def term (R : Radix) (T : Table) (p o : Bool) (js : List Nat) (s : Bits) : Nat :=
  if odd s = o then R.mono p (selected T js s) else 0
def half (R : Radix) (T : Table) (p o : Bool) (js : List Nat) : Nat :=
  total (masks js) (term R T p o js)
def gapProd (R : Radix) (T : Table) (p : Bool) (js : List Nat) : Nat :=
  js.foldr (fun j n => (R.mono p (T.slot j) - 1) * n) 1

theorem termOn (p o : Bool) (j : Nat) (js : List Nat) (s : Bits) :
    term R T p o (j::js) (true::s) = R.mono p (T.slot j) * term R T p (!o) js s := by
  change (if (!odd s) = o then R.mono p (add (T.slot j) (selected T js s)) else 0) = _
  unfold term
  rw [monoPlus]
  cases odd s <;> cases o <;> rfl

theorem splitHalf (p o : Bool) (j : Nat) (js : List Nat) :
    half R T p o (j::js) = half R T p o js + R.mono p (T.slot j) * half R T p (!o) js := by
  change total (bindL (masks js) low) _ = _
  rw [totBind]
  unfold half
  rw [← totScale,← totPlus]
  apply totEq
  intro s _
  change term R T p o (j::js) (false::s) + (term R T p o (j::js) (true::s) + 0) = _
  rw [termOn]; rfl

def oddLen (js : List Nat) : Bool := js.foldr (fun _ b => !b) false

theorem halves (p : Bool) (js : List Nat) :
    half R T p (oddLen js) js = half R T p (!oddLen js) js + gapProd R T p js := by
  induction js with
  | nil => cases p <;> rfl
  | cons j js ih =>
    change half R T p (!oddLen js) (j::js) = half R T p (!!oddLen js) (j::js) + _
    rw [splitHalf,splitHalf]
    rw [Bool.not_not]
    generalize half R T p (oddLen js) js = E at ih ⊢
    generalize half R T p (!oddLen js) js = O at ih ⊢
    change O + _ * E = E + _ * O + (R.mono p (T.slot j) - 1) * gapProd R T p js
    generalize gapProd R T p js = y at ih ⊢
    obtain ⟨x,hx⟩ := Nat.le.dest (monoPos (R := R) p (T.slot j))
    have hx' : R.mono p (T.slot j) = 1 + x := hx.symm
    rw [hx',WidthFour.drop,ih]
    nring [x,y,O]

def expo (R : Radix) (T : Table) (p : Bool) (x : Atom) : Nat := R.index (turn p (label T x))

theorem leaf (p : Bool) (r : Line) (s : Bits) :
    R.cap ^ expo R T p ⟨r,s⟩ = R.mono p r.base * term R T p false r.extra s +
                         R.mono (!p) r.base * term R T (!p) true r.extra s := by
  change R.mono p (turn (odd s) (add r.base (selected T r.extra s))) = _
  unfold term
  cases odd s with
  | false => exact monoPlus _ _ _
  | true =>
    rw [ite_eq_right (show true ≠ false from fun h => by cases h), Nat.mul_zero,Nat.zero_add]
    cases p
    · exact monoPlus true _ _
    · exact monoPlus false _ _

theorem lineSum (p : Bool) (r : Line) :
    total (block r) (fun x => R.cap ^ expo R T p x) =
    R.mono p r.base * half R T p false r.extra + R.mono (!p) r.base * half R T (!p) true r.extra := by
  rw [blockTotal]
  unfold half
  rw [← totScale,← totScale,← totPlus]
  exact totEq _ (fun s _ => leaf p r s)

def lineVal (R : Radix) (T : Table) (p : Bool) (r : Line) : Nat :=
  R.mono p r.base * gapProd R T p r.extra
def tableVal (R : Radix) (T : Table) (p : Bool) : Nat := total T.lines (lineVal R T p)

theorem linePair (r : Line) :
    total (block r) (fun x => R.cap ^ expo R T false x) + lineVal R T (!oddLen r.extra) r =
    total (block r) (fun x => R.cap ^ expo R T true x) + lineVal R T (oddLen r.extra) r := by
  rw [lineSum,lineSum,show (!false) = true from rfl,show (!true) = false from rfl]
  have f := halves (R := R) (T := T) false r.extra
  have t := halves (R := R) (T := T) true r.extra
  unfold lineVal
  cases h : oddLen r.extra
  · rw [h] at f t
    change _ + _ * half R T true true _ + R.mono true _ * gapProd R T true _ =
      _ + _ * half R T false true _ + R.mono false _ * gapProd R T false _
    change half R T false false _ = half R T false true _ + _ at f
    change half R T true false _ = half R T true true _ + _ at t
    rw [f,t]
    generalize R.mono false r.base = a
    generalize R.mono true r.base = b
    generalize half R T false true r.extra = c
    generalize half R T true true r.extra = d
    generalize gapProd R T false r.extra = g
    generalize gapProd R T true r.extra = q
    nring [a,b,c,d,g,q]
  · rw [h] at f t
    change _ + _ * half R T true true _ + R.mono false _ * gapProd R T false _ =
      _ + _ * half R T false true _ + R.mono true _ * gapProd R T true _
    change half R T false true _ = half R T false false _ + _ at f
    change half R T true true _ = half R T true false _ + _ at t
    rw [f,t]
    generalize R.mono false r.base = a
    generalize R.mono true r.base = b
    generalize half R T false false r.extra = c
    generalize half R T true false r.extra = d
    generalize gapProd R T false r.extra = g
    generalize gapProd R T true r.extra = q
    nring [a,b,c,d,g,q]

def maxSel (T : Table) (js : List Nat) : Wt := js.foldr (fun j w => add (T.slot j) w) zeroW
def within (u v : Wt) : Prop := u.d ≤ v.d ∧ u.a ≤ v.a ∧ u.b ≤ v.b
theorem addWithin (w : Wt) {u v : Wt} (h : within u v) : within (add w u) (add w v) :=
  ⟨Nat.add_le_add_left h.1 _,Nat.add_le_add_left h.2.1 _,Nat.add_le_add_left h.2.2 _⟩
theorem selWithin (js : List Nat) (s : Bits) : within (selected T js s) (maxSel T js) := by
  induction js generalizing s with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | cons j js ih =>
    cases s with
    | nil => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    | cons b s =>
      cases b with
      | true => exact addWithin (T.slot j) (ih s)
      | false =>
        have h := ih s
        exact ⟨Nat.le_trans h.1 (Nat.le_add_left _ (T.slot j).d),
          Nat.le_trans h.2.1 (Nat.le_add_left _ (T.slot j).a),
          Nat.le_trans h.2.2 (Nat.le_add_left _ (T.slot j).b)⟩

def smallLine (R : Radix) (T : Table) (q : Bool) (r : Line) : Bool :=
  let v := add r.base (maxSel T r.extra)
  decide (v.d < R.D) && (decide (v.a < R.S) && (decide (v.b < R.S) && decide (oddLen r.extra = q)))

theorem andSplit {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl,h⟩

theorem smallSpec {q : Bool} {r : Line} (h : smallLine R T q r = true) :
    R.Small (add r.base (maxSel T r.extra)) ∧ oddLen r.extra = q := by
  obtain ⟨a,h⟩ := andSplit h
  obtain ⟨b,h⟩ := andSplit h
  obtain ⟨c,h⟩ := andSplit h
  exact ⟨⟨of_decide_eq_true a,of_decide_eq_true b,of_decide_eq_true c⟩,of_decide_eq_true h⟩

theorem labelSmall {x : Atom} (h : R.Small (add x.r.base (maxSel T x.r.extra))) :
    R.Small (label T x) := by
  have z := addWithin x.r.base (selWithin (T := T) x.r.extra x.bits)
  exact turnSmall _ ⟨Nat.lt_of_le_of_lt z.1 h.1,Nat.lt_of_le_of_lt z.2.1 h.2.1,
    Nat.lt_of_le_of_lt z.2.2 h.2.2⟩

theorem labelsDigit (small : ∀ x, x ∈ atoms T → R.Small (label T x)) {k : Wt} (hk : R.Small k)
    (p : Bool) : labels T (turn p k) = digit (atoms T) (expo R T p) (R.index k) := by
  apply totEq
  intro x hx
  have h := turnSmall p (small x hx)
  unfold bitAt expo
  by_cases u : label T x = turn p k
  · rw [ite_eq_left u,u,turn_turn,ite_eq_left rfl]
  · rw [ite_eq_right u,ite_eq_right]
    intro t
    exact u ((turn_turn p (label T x)).symm.trans (congrArg (turn p) (indexInj h hk t)))

theorem balanced_of_value (R : Radix) (T : Table) (q : Bool)
    (small : every T.lines (smallLine R T q) = true) (cap : termCount T < R.cap)
    (eq : tableVal R T false = tableVal R T true) : Balanced T := by
  have sm : ∀ x, x ∈ atoms T → R.Small (label T x) := fun x hx =>
    labelSmall (smallSpec (eAll small (inAtoms.mp hx).1)).1
  have len : (atoms T).length < R.cap := by rw [atomsLen]; exact cap
  have sums : total (atoms T) (fun x => R.cap ^ expo R T false x) =
      total (atoms T) (fun x => R.cap ^ expo R T true x) := by
    have all : total (atoms T) (fun x => R.cap ^ expo R T false x) + tableVal R T (!q) =
        total (atoms T) (fun x => R.cap ^ expo R T true x) + tableVal R T q := by
      rw [atoms,totBind,totBind,tableVal,tableVal,← totPlus,← totPlus]
      apply totEq
      intro r m
      have e := linePair (R := R) (T := T) r
      rw [(smallSpec (eAll small m)).2] at e
      exact e
    have e2 : tableVal R T (!q) = tableVal R T q := by
      cases q
      · exact eq.symm
      · exact eq
    rw [e2] at all
    exact cancel all
  intro k
  by_cases h : k.d < R.D ∧ k.a < R.S ∧ k.b < R.S
  · refine (labelsDigit sm h false).trans (Eq.trans ?_ (labelsDigit sm h true).symm)
    exact digitsEqual len sums _
  · have z : ∀ j, ¬ R.Small j → labels T j = 0 := by
      intro j nj
      apply totOff
      intro x hx
      exact ite_eq_right (fun e : label T x = j => nj (e ▸ sm x hx))
    rw [z k h,z (flip k) (fun t => h (flipSmall t))]

inductive Tree where
  | leaf (i : Nat) (w : Wt)
  | mul (j : Nat) (t : Tree)
  | plus (a b : Tree)

def Radix.shift (R : Radix) (p : Bool) (u : Wt) : Nat := Nat.mul R.bits (R.index (turn p u))

def Tree.eval (R : Radix) (T : Table) (p : Bool) : Tree → Nat
  | .leaf _ w => Nat.shiftLeft 1 (R.shift p w)
  | .mul j t => Nat.sub (Nat.shiftLeft (t.eval R T p) (R.shift p (T.slot j))) (t.eval R T p)
  | .plus a b => Nat.add (a.eval R T p) (b.eval R T p)

def insertN (j : Nat) : List Nat → List Nat
  | [] => [j]
  | k::ks => if Nat.ble j k then j::k::ks else k::insertN j ks
abbrev Item := Nat × Wt × List Nat
def Tree.flat : Tree → List Nat → List Item → List Item
  | .leaf i w, js, out => (i,w,js)::out
  | .mul j t, js, out => t.flat (insertN j js) out
  | .plus a b, js, out => a.flat js (b.flat js out)
def insertI (x : Item) : List Item → List Item
  | [] => [x]
  | y::ys => if Nat.ble x.1 y.1 then x::y::ys else y::insertI x ys
def sortI (xs : List Item) : List Item := xs.foldr insertI []
def numbered : Nat → List Line → List Item
  | _, [] => []
  | n, r::rs => (n,r.base,r.extra)::numbered (n+1) rs

theorem shiftPow (n e : Nat) : Nat.shiftLeft n e = n * 2^e := by
  induction e generalizing n with
  | zero => exact (Nat.mul_one n).symm
  | succ e ih =>
    change Nat.shiftLeft (2*n) e = _
    rw [ih,Nat.pow_succ,Nat.mul_comm 2 n,NatLemmas.mul_assoc,Nat.mul_comm 2]
theorem powMul (a b c : Nat) : a ^ (b*c) = (a^b)^c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,powPlus,ih,Nat.pow_succ]
theorem shiftMono (p : Bool) (u : Wt) (n : Nat) :
    Nat.shiftLeft n (R.shift p u) = n * R.mono p u := by
  rw [shiftPow]
  exact congrArg (n * ·) (powMul 2 R.bits _)

def itemVal (R : Radix) (T : Table) (p : Bool) (x : Item) : Nat :=
  R.mono p x.2.1 * gapProd R T p x.2.2

theorem gapInsert (p : Bool) (j : Nat) (js : List Nat) :
    gapProd R T p (insertN j js) = (R.mono p (T.slot j) - 1) * gapProd R T p js := by
  induction js with
  | nil => rfl
  | cons k ks ih =>
    unfold insertN
    split
    · rfl
    · change (R.mono p (T.slot k) - 1) * gapProd R T p (insertN j ks) = _ * (_ * gapProd R T p ks)
      rw [ih,NatLemmas.mul_left_comm]

theorem subOne (x v : Nat) : v*x - v = (x-1)*v := by
  cases x with
  | zero => rw [Nat.mul_zero]; exact (Nat.zero_sub v).trans (Nat.zero_mul v).symm
  | succ x => rw [Nat.mul_succ,dropR]; exact Nat.mul_comm _ _

theorem flatVal (p : Bool) (t : Tree) (js : List Nat) (out : List Item) :
    total (t.flat js out) (itemVal R T p) =
    t.eval R T p * gapProd R T p js + total out (itemVal R T p) := by
  induction t generalizing js out with
  | leaf i w =>
    change R.mono p w * gapProd R T p js + _ = Nat.shiftLeft 1 (R.shift p w) * _ + _
    rw [shiftMono,Nat.one_mul]; rfl
  | mul j t ih =>
    change total (t.flat (insertN j js) out) _ =
      (Nat.shiftLeft (t.eval R T p) (R.shift p (T.slot j)) - t.eval R T p) * _ + _
    rw [ih,gapInsert,shiftMono,subOne,← NatLemmas.mul_assoc,Nat.mul_comm (t.eval R T p)]
  | plus a b iha ihb =>
    change total (a.flat js (b.flat js out)) _ = (a.eval R T p + b.eval R T p) * _ + _
    rw [iha,ihb,dist,Nat.add_assoc]

theorem insertTotal (f : Item → Nat) (x : Item) (xs : List Item) :
    total (insertI x xs) f = f x + total xs f := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertI
    split
    · rfl
    · change f y + total (insertI x ys) f = f x + (f y + total ys f)
      rw [ih,Nat.add_left_comm]
theorem sortTotal (f : Item → Nat) (xs : List Item) : total (sortI xs) f = total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total (insertI x (sortI xs)) f = _
    rw [insertTotal,ih]; rfl
theorem numberedTotal (p : Bool) (n : Nat) (rs : List Line) :
    total (numbered n rs) (itemVal R T p) = total rs (lineVal R T p) := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih => exact congrArg (lineVal R T p r + ·) (ih _)

theorem treeValue (t : Tree) (h : sortI (t.flat [] []) = numbered 0 T.lines) (p : Bool) :
    t.eval R T p = tableVal R T p := by
  have e := flatVal (R := R) (T := T) p t [] []
  rw [← sortTotal,h,numberedTotal] at e
  exact (Nat.mul_one _).symm.trans e.symm

#print axioms digitsEqual
#print axioms halves
#print axioms linePair
#print axioms balanced_of_value
#print axioms treeValue
end Narayana
