import Narayana.Kit

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

theorem wEq {v u : Wt} (d : v.d = u.d) (a : v.a = u.a) (b : v.b = u.b) : v = u := by
  cases v; cases u; dsimp only at d a b; cases d; cases a; cases b; rfl
theorem plusL (u : Wt) : add zeroW u = u := by
  unfold add zeroW
  dsimp only
  rw [Nat.zero_add,Nat.zero_add,Nat.zero_add]
theorem plusR (u : Wt) : add u zeroW = u := rfl
theorem plusC (u v : Wt) : add u v = add v u := by
  unfold add
  rw [Nat.add_comm u.d,Nat.add_comm u.a,Nat.add_comm u.b]
theorem plusA (u v w : Wt) : add (add u v) w = add u (add v w) := by
  unfold add
  dsimp only
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
theorem plusX (u v w : Wt) : add u (add v w) = add v (add u w) := by
  rw [← plusA,plusC u,plusA]
theorem flip_flip (u : Wt) : flip (flip u) = u := rfl
theorem flip_add (u v : Wt) : flip (add u v) = add (flip u) (flip v) := rfl
theorem turn_add (p : Bool) (u v : Wt) : turn p (add u v) = add (turn p u) (turn p v) := by
  cases p <;> rfl
theorem turn_turn (p : Bool) (u : Wt) : turn p (turn p u) = u := by cases p <;> rfl
theorem dist (x y z : Nat) : (x+y)*z = x*z + y*z := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]

structure Valid (T : Table) : Prop where
  mirLt : ∀ j, j < T.size → T.mir j < T.size
  mirMir : ∀ j, j < T.size → T.mir (T.mir j) = j
  mirSlot : ∀ j, j < T.size → T.slot (T.mir j) = flip (T.slot j)
  linesU : Unique T.lines
  extraU : ∀ r, r ∈ T.lines → Unique r.extra
  extraLt : ∀ r, r ∈ T.lines → ∀ j, j ∈ r.extra → j < T.size

variable (T : Table)

def Full (v : Vec) : Prop := v.length = T.size
def value (f : Nat → Nat) : Wt :=
  ⟨total T.ix f, total T.ix (fun j => f j * (T.slot j).a), total T.ix (fun j => f j * (T.slot j).b)⟩
def weight (v : Vec) : Wt := value T (readV v)
def reflect (v : Vec) : Vec := tab T.size (fun i => readV v (T.mir i))

variable {T}

theorem ixIn {j : Nat} : j ∈ T.ix ↔ j < T.size := inSeq
theorem ixUnique : Unique T.ix := seqUnique _

theorem valueEq {f g : Nat → Nat} (h : ∀ j, j < T.size → f j = g j) : value T f = value T g := by
  unfold value
  rw [totEq T.ix (fun j hj => h j (ixIn.mp hj)),
      totEq T.ix (f := fun j => f j * (T.slot j).a) (g := fun j => g j * (T.slot j).a)
        (fun j hj => congrArg (· * (T.slot j).a) (h j (ixIn.mp hj))),
      totEq T.ix (f := fun j => f j * (T.slot j).b) (g := fun j => g j * (T.slot j).b)
        (fun j hj => congrArg (· * (T.slot j).b) (h j (ixIn.mp hj)))]

theorem weightTab (f : Nat → Nat) : weight T (tab T.size f) = value T f :=
  valueEq (fun _ h => tabRead _ _ h)

theorem valuePlus (f g : Nat → Nat) :
    value T (fun i => f i + g i) = add (value T f) (value T g) := by
  apply wEq <;> dsimp only [value,add]
  · exact totPlus _ _ _
  · rw [← totPlus]; apply totEq; intro i _; exact dist _ _ _
  · rw [← totPlus]; apply totEq; intro i _; exact dist _ _ _

theorem valueZero : value T (fun _ => 0) = zeroW := by
  apply wEq <;> dsimp only [value,zeroW]
  · exact totZero _
  · apply totOff; intro i _; exact Nat.zero_mul _
  · apply totOff; intro i _; exact Nat.zero_mul _

theorem slotD (j : Nat) : (T.slot j).d = 1 := rfl

def unit (j c i : Nat) : Nat := if i = j then c else 0
theorem unitOn (j c : Nat) : unit j c j = c := ite_eq_left rfl
theorem unitOff {i j : Nat} (c : Nat) (h : i ≠ j) : unit j c i = 0 := ite_eq_right h
def times (c : Nat) (w : Wt) : Wt := ⟨c * w.d, c * w.a, c * w.b⟩
theorem timesOne (w : Wt) : times 1 w = w :=
  wEq (Nat.one_mul _) (Nat.one_mul _) (Nat.one_mul _)

theorem valueUnit {j : Nat} (h : j < T.size) (c : Nat) :
    value T (unit j c) = times c (T.slot j) := by
  apply wEq <;> dsimp only [value,times]
  · rw [focus ixUnique (ixIn.mpr h) _ (fun i _ n => unitOff c n),unitOn,slotD,Nat.mul_one]
  · rw [focus ixUnique (ixIn.mpr h) (fun i => unit j c i * (T.slot i).a)
      (fun i _ n => by rw [unitOff c n,Nat.zero_mul]),unitOn]
  · rw [focus ixUnique (ixIn.mpr h) (fun i => unit j c i * (T.slot i).b)
      (fun i _ n => by rw [unitOff c n,Nat.zero_mul]),unitOn]

theorem reflectFull (v : Vec) : Full T (reflect T v) := tabFull _ _
theorem reflect_reflect (hT : Valid T) {v : Vec} (h : Full T v) : reflect T (reflect T v) = v := by
  refine Eq.trans (tabEq ?_) (readTab T.size v h)
  intro i hi
  change readV (tab _ _) (T.mir i) = _
  rw [tabRead _ _ (hT.mirLt i hi),hT.mirMir i hi]

theorem reflectWeight (hT : Valid T) (v : Vec) : weight T (reflect T v) = flip (weight T v) := by
  have ok : ∀ x, x ∈ T.ix → T.mir x ∈ T.ix ∧ T.mir (T.mir x) = x := fun x h =>
    ⟨ixIn.mpr (hT.mirLt x (ixIn.mp h)),hT.mirMir x (ixIn.mp h)⟩
  rw [reflect,weightTab]
  apply wEq <;> dsimp only [weight,flip,value] <;> apply reindex ixUnique T.mir ok
  · intro i _; rfl
  · intro i hi; rw [hT.mirSlot i (ixIn.mp hi)]; rfl
  · intro i hi; rw [hT.mirSlot i (ixIn.mp hi)]; rfl

def Legal (T : Table) (x : Atom) : Prop := x.r ∈ T.lines ∧ x.bits.length = x.r.extra.length

def mark (js : List Nat) (s : Bits) (i : Nat) : Nat :=
  js.foldr (fun j f t => match t with
    | [] => 0
    | b::bs => if b then unit j 1 i + f bs else f bs)
    (fun _ => 0) s

theorem markOff (js : List Nat) (s : Bits) {i : Nat} (h : i ∈ js → False) : mark js s i = 0 := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      have e := ih s (fun m => h (.tail _ m))
      cases b
      · exact e
      · change unit j 1 i + mark js s i = 0
        rw [unitOff 1 (fun t : i = j => h (t.symm ▸ List.Mem.head js)),e]

theorem tailU {j : A} {js : List A} (h : Unique (j::js)) : Unique js := by
  cases h with | cons _ u => exact u
theorem headU {j : A} {js : List A} (h : Unique (j::js)) : j ∈ js → False := by
  cases h with | cons n _ => exact n

theorem markLe {js : List Nat} (g : Unique js) (s : Bits) (i : Nat) : mark js s i ≤ 1 := by
  induction js generalizing s with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    cases s with
    | nil => exact Nat.zero_le _
    | cons b s =>
      cases b
      · exact ih (tailU g) s
      · change unit j 1 i + mark js s i ≤ 1
        by_cases e : i = j
        · rw [e,unitOn,markOff js s (headU g)]; exact Nat.le_refl _
        · rw [unitOff 1 e,Nat.zero_add]; exact ih (tailU g) s

theorem marked {js : List Nat} (g : ∀ j, j ∈ js → j < T.size) (s : Bits) :
    value T (mark js s) = selected T js s := by
  induction js generalizing s with
  | nil => exact valueZero
  | cons j js ih =>
    cases s with
    | nil => exact valueZero
    | cons b s =>
      cases b
      · exact ih (fun j m => g j (.tail _ m)) s
      · change value T (fun i => unit j 1 i + mark js s i) = add (T.slot j) (selected T js s)
        rw [valuePlus,valueUnit (g _ (.head _)),ih (fun j m => g j (.tail _ m)),timesOne]

def reserve (T : Table) (x : Atom) (v : Vec) : Vec :=
  tab T.size (fun j => mark x.r.extra x.bits j + readV v j)
def free (T : Table) (x : Atom) (v : Vec) : Vec :=
  tab T.size (fun j => readV v j - mark x.r.extra x.bits j)
def Covered (T : Table) (x : Atom) (v : Vec) : Prop :=
  ∀ j, j < T.size → mark x.r.extra x.bits j ≤ readV v j

theorem assigned (x : Atom) (v : Vec) : Covered T x (reserve T x v) := by
  intro j h
  rw [reserve,tabRead _ _ h]
  exact Nat.le_add_right _ _

theorem released (x : Atom) {v : Vec} (h : Full T v) : free T x (reserve T x v) = v := by
  refine Eq.trans (tabEq ?_) (readTab T.size v h)
  intro j hj
  rw [reserve,tabRead _ _ hj,WidthFour.drop]

theorem reserved {x : Atom} {v : Vec} (h : Full T v) (c : Covered T x v) :
    reserve T x (free T x v) = v := by
  refine Eq.trans (tabEq ?_) (readTab T.size v h)
  intro j hj
  rw [free,tabRead _ _ hj,WidthFour.rejoin (c j hj)]

theorem reserveW (hT : Valid T) {x : Atom} (h : Legal T x) (v : Vec) :
    weight T (reserve T x v) = add (selected T x.r.extra x.bits) (weight T v) := by
  rw [reserve,weightTab,valuePlus,marked (hT.extraLt _ h.1)]; rfl

def blanks (js : List Nat) : Bits := js.map (fun _ => false)
def quiet (v : Vec) (js : List Nat) : Bool := every js (fun j => decide (readV v j = 0))

theorem zeroMarks (js : List Nat) (j : Nat) : mark js (blanks js) j = 0 := by
  induction js with
  | nil => rfl
  | cons _ _ ih => exact ih
theorem oddBlanks (js : List Nat) : odd (blanks js) = false := by
  induction js with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem quietTail {v : Vec} {j : Nat} {js : List Nat} (q : quiet v (j::js) = true) :
    readV v j = 0 ∧ quiet v js = true := by
  have z : readV v j = 0 := of_decide_eq_true (eAll q (.head _))
  change (decide (readV v j = 0) && quiet v js) = true at q
  rw [z,decide_eq_true rfl] at q
  exact ⟨z,q⟩

theorem zeros (n : Nat) (v : Vec) (js : List Nat) (s : Bits)
    (q : quiet v js = true) (l : s.length = js.length) (g : ∀ j, j ∈ js → j < n)
    (c : ∀ i, i < n → mark js s i ≤ readV v i) : s = blanks js := by
  induction js generalizing s with
  | nil =>
    cases s
    · rfl
    · cases l
  | cons j js ih =>
    cases s with
    | nil => cases l
    | cons b s =>
      obtain ⟨z,q⟩ := quietTail q
      cases b with
      | false =>
        exact congrArg (List.cons false) (ih s q (Nat.succ.inj l) (fun j m => g j (.tail _ m)) c)
      | true =>
        have h : unit j 1 j + mark js s j ≤ readV v j := c j (g _ (.head _))
        rw [z,unitOn,Nat.add_comm] at h
        exact (Nat.not_succ_le_zero _ h).elim

theorem togZero {v : Vec} {i : Nat} (h : readV v i = 0) (js : List Nat) (s : Bits) :
    mark js (toggle v js s) i = mark js s i := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      rw [togstep]
      by_cases z : readV v j = 0
      · rw [ite_eq_left z]
        cases b
        · exact ih s
        · exact congrArg (unit j 1 i + ·) (ih s)
      · rw [ite_eq_right z]
        have u : unit j 1 i = 0 := unitOff 1 (fun e : i = j => z (e ▸ h))
        have e : mark (j::js) (true::s) i = mark (j::js) (false::s) i :=
          (congrArg (· + mark js s i) u).trans (Nat.zero_add _)
        cases b
        · exact e
        · exact e.symm

theorem togLength (v : Vec) (js : List Nat) (s : Bits) :
    (toggle v js s).length = s.length := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      rw [togstep]
      split
      · exact congrArg Nat.succ (ih s)
      · rfl

theorem togRest (v : Vec) (js : List Nat) (s : Bits) (q : quiet v js = true) :
    toggle v js s = s := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      obtain ⟨z,q⟩ := quietTail q
      rw [togstep,ite_eq_left z,ih s q]

theorem togSign (v : Vec) (js : List Nat) (s : Bits)
    (l : s.length = js.length) (q : quiet v js = false) :
    odd (toggle v js s) = !odd s := by
  induction js generalizing s with
  | nil => cases q
  | cons j js ih =>
    cases s with
    | nil => cases l
    | cons b s =>
      rw [togstep]
      by_cases h : readV v j = 0
      · rw [ite_eq_left h]
        change (decide (readV v j = 0) && quiet v js) = false at q
        rw [h,decide_eq_true rfl] at q
        have e := ih s (Nat.succ.inj l) q
        cases b
        · exact e
        · exact congrArg Bool.not e
      · rw [ite_eq_right h]
        cases b
        · rfl
        · exact (Bool.not_not _).symm

def OK (T : Table) (z : State) : Prop := Legal T z.x ∧ Full T z.v ∧ Covered T z.x z.v
def score (T : Table) (z : State) : Wt := add z.x.r.base (weight T z.v)

def color (T : Table) (z : State) : Wt := turn (odd z.x.bits) (score T z)

theorem tog_rest (z : State) : rest (tog z) = rest z := rfl
theorem tog_fixed {z : State} (h : rest z = true) : tog z = z := by
  unfold tog; rw [togRest _ _ _ h]
theorem tog_ok (hT : Valid T) {z : State} (h : OK T z) : OK T (tog z) := by
  refine ⟨⟨h.1.1,(togLength _ _ _).trans h.1.2⟩, h.2.1,?_⟩
  intro i hi
  change mark z.x.r.extra (toggle z.v z.x.r.extra z.x.bits) i ≤ readV z.v i
  by_cases e : readV z.v i = 0
  · rw [togZero e]; exact h.2.2 i hi
  · exact Nat.le_trans (markLe (hT.extraU _ h.1.1) _ _)
      (Nat.lt_of_le_of_ne (Nat.zero_le _) (Ne.symm e))
theorem tog_score (z : State) : score T (tog z) = score T z := rfl

theorem atRest (hT : Valid T) {z : State} (h : OK T z) (r : rest z = true) :
    z.x.bits = blanks z.x.r.extra :=
  zeros T.size _ _ _ r h.1.2 (hT.extraLt _ h.1.1) h.2.2

theorem fix_iff_rest (z : State) (l : z.x.bits.length = z.x.r.extra.length) :
    tog z = z ↔ rest z = true := by
  constructor
  · intro e
    cases q : rest z with
    | true => rfl
    | false =>
      have s := togSign z.v z.x.r.extra z.x.bits l q
      have t : toggle z.v z.x.r.extra z.x.bits = z.x.bits := congrArg (fun w => w.x.bits) e
      rw [t] at s
      cases o : odd z.x.bits <;> rw [o] at s <;> cases s
  · exact tog_fixed

theorem colorRest (hT : Valid T) {z : State} (h : OK T z) (r : rest z = true) :
    color T z = score T z := by
  rw [color,atRest hT h r,oddBlanks]; rfl

theorem tog_color {z : State} (h : OK T z) (r : rest z = false) :
    color T (tog z) = flip (color T z) := by
  change turn (odd (toggle z.v z.x.r.extra z.x.bits)) (score T z) =
    flip (turn (odd z.x.bits) (score T z))
  rw [togSign _ _ _ h.1.2 r]
  cases odd z.x.bits <;> rfl

#print axioms reflectWeight
#print axioms reserveW
#print axioms tog_ok
#print axioms fix_iff_rest
#print axioms tog_color
end Narayana
