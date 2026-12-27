import WidthSix.Charges
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def quiet (v : Vec) (js : List Nat) := every js (fun j => decide (readV v j = 0))
def blanks (js : List Nat) : Bits := js.map (fun _ => false)

theorem zeroMarks (js : List Nat) (j : Nat) : mark js (blanks js) j = 0 := by
  induction js with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem oddBlanks (js : List Nat) : odd (blanks js) = false := by
  induction js with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem zeros (v : Vec) (js : List Nat) (s : Bits)
    (q : quiet v js = true) (l : s.length = js.length) (g : OnGrid js)
    (c : ∀ i, i ∈ ix → mark js s i ≤ readV v i) : s = blanks js := by
  induction js generalizing s with
  | nil =>
    cases s
    · rfl
    · cases l
  | cons j js ih =>
    cases s with
    | nil => cases l
    | cons b s =>
      have z : readV v j = 0 := of_decide_eq_true (eAll q (.head _))
      change (decide (readV v j = 0) && quiet v js) = true at q
      rw [z,decide_eq_true rfl] at q
      cases b with
      | false =>
        exact congrArg (List.cons false) (ih s q (Nat.succ.inj l) (tailGrid g) c)
      | true =>
        have h : unit j j + mark js s j ≤ readV v j := c j (g.2 _ (.head _))
        rw [z,unit,ite_eq_left rfl,Nat.add_comm] at h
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
        · exact congrArg (unit j i + ·) (ih s)
      · rw [ite_eq_right z]
        have u : unit j i = 0 := ite_eq_right (fun e : i = j => z (e ▸ h))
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
      have z : readV v j = 0 := of_decide_eq_true (eAll q (.head _))
      change (decide (readV v j = 0) && quiet v js) = true at q
      rw [z,decide_eq_true rfl] at q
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

structure State where
  x : Atom
  v : Vec
  deriving DecidableEq
def OK (z : State) := Legal z.x ∧ Full z.v ∧ Covered z.x z.v
def rest (z : State) := quiet z.v z.x.r.extra
def score (z : State) := add z.x.r.base (weight z.v)
def orient (z : State) := turn (odd z.x.bits) (score z)
def T (z : State) : State := ⟨⟨z.x.r,toggle z.v z.x.r.extra z.x.bits⟩,z.v⟩

theorem Tinv (z : State) : T (T z) = z := by
  unfold T; dsimp only
  rw [toggle_twice]
theorem Trest (z : State) : rest (T z) = rest z := rfl
theorem Tfixed {z : State} (h : rest z = true) : T z = z := by
  unfold T; rw [togRest _ _ _ h]
theorem TOK {z : State} (h : OK z) : OK (T z) := by
  refine ⟨⟨h.1.1,(togLength _ _ _).trans h.1.2⟩, h.2.1,?_⟩
  intro i hi
  change mark z.x.r.extra (toggle z.v z.x.r.extra z.x.bits) i ≤ readV z.v i
  by_cases e : readV z.v i = 0
  · rw [togZero e]; exact h.2.2 i hi
  · exact Nat.le_trans (markLe (extraGrid h.1.1) _ _) (Nat.lt_of_le_of_ne (Nat.zero_le _) (Ne.symm e))

theorem atRest {z : State} (h : OK z) (r : rest z = true) :
    z.x.bits = blanks z.x.r.extra :=
  zeros _ _ _ r h.1.2 (extraGrid h.1.1) h.2.2

theorem orientRest {z : State} (h : OK z) (r : rest z = true) : orient z = score z := by
  rw [orient,atRest h r,oddBlanks]; rfl

theorem Torient {z : State} (h : OK z) (r : rest z = false) : orient (T z) = flip (orient z) := by
  change turn (odd (toggle z.v z.x.r.extra z.x.bits)) (score z) = flip (turn (odd z.x.bits) (score z))
  rw [togSign _ _ _ h.1.2 r]
  cases odd z.x.bits <;> rfl

#print axioms Tinv
#print axioms TOK
#print axioms Torient
#print axioms orientRest
#print axioms instDecidableEqState
end WidthSix
