import WidthSix.Vector
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def goodSlots (js : List Nat) :=
  (uniq js).2 && every js (fun j => decide (j < 29))
theorem allExtra : every rows (fun r => goodSlots r.extra) = true := by decide +kernel

def OnGrid (js : List Nat) := Unique js ∧ ∀ j, j ∈ js → j ∈ ix
theorem extraGrid {r : Row} (h : r ∈ rows) : OnGrid r.extra := by
  have e : goodSlots r.extra = true := eAll allExtra h
  unfold goodSlots at e
  cases p : (uniq r.extra).2 with
  | false => rw [p] at e; cases e
  | true =>
    rw [p] at e
    have d : every r.extra (fun j => decide (j < 29)) = true := e
    exact ⟨(uniqOK r.extra).2 p, fun j m => inSeq.mpr (of_decide_eq_true (eAll d m))⟩

theorem tailGrid {j : Nat} {js : List Nat} (h : OnGrid (j::js)) : OnGrid js := by
  have q := h.1
  cases q with
  | cons _ u => exact ⟨u,fun _ m => h.2 _ (.tail _ m)⟩
theorem fresh {j : Nat} {js : List Nat} (h : OnGrid (j::js)) : j ∈ js → False := by
  have q := h.1
  cases q with
  | cons n _ => exact n

def unit (j i : Nat) := if i = j then 1 else 0
def mark (js : List Nat) (s : Bits) (i : Nat) : Nat :=
  js.foldr (fun j f t => match t with
    | [] => 0
    | b::bs => if b then unit j i + f bs else f bs)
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
      · change unit j i + mark js s i = 0
        rw [unit,ite_eq_right (fun t : i = j => h (t.symm ▸ List.Mem.head js)),e]

theorem markLe {js : List Nat} (g : OnGrid js) (s : Bits) (i : Nat) : mark js s i ≤ 1 := by
  induction js generalizing s with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    cases s with
    | nil => exact Nat.zero_le _
    | cons b s =>
      cases b
      · exact ih (tailGrid g) s
      · change unit j i + mark js s i ≤ 1
        unfold unit
        by_cases e : i = j
        · rw [ite_eq_left e,e,markOff js s (fresh g)]; exact Nat.le_refl _
        · rw [ite_eq_right e,Nat.zero_add]; exact ih (tailGrid g) s

theorem zeroValue : value (fun _ => 0) = zeroW := by
  apply wEq <;> dsimp only [value,zeroW]
  · exact totZero ix
  · apply totOff; intro i _; exact Nat.zero_mul _
  · apply totOff; intro i _; exact Nat.zero_mul _

theorem valueUnit {j : Nat} (h : j ∈ ix) : value (unit j) = slot j := by
  have e : unit j j = 1 := ite_eq_left rfl
  have off (i : Nat) (n : i ≠ j) : unit j i = 0 := ite_eq_right n
  apply wEq <;> dsimp only [value]
  · exact (focus ixUnique h _ (fun i _ n => off i n)).trans e
  · rw [focus ixUnique h (fun i => unit j i * (slot i).a)
      (fun i _ n => by rw [off i n,Nat.zero_mul]),e,Nat.one_mul]
  · rw [focus ixUnique h (fun i => unit j i * (slot i).b)
      (fun i _ n => by rw [off i n,Nat.zero_mul]),e,Nat.one_mul]

theorem dist (x y z : Nat) : (x+y)*z = x*z + y*z := by
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]

theorem valuePlus (f g : Nat → Nat) :
    value (fun i => f i + g i) = add (value f) (value g) := by
  apply wEq <;> dsimp only [value,add]
  · exact totPlus _ _ _
  · rw [← totPlus]; apply totEq; intro i _; exact dist _ _ _
  · rw [← totPlus]; apply totEq; intro i _; exact dist _ _ _

theorem marked {js : List Nat} (g : OnGrid js) (s : Bits) :
    value (mark js s) = selected js s := by
  induction js generalizing s with
  | nil => exact zeroValue
  | cons j js ih =>
    cases s with
    | nil => exact zeroValue
    | cons b s =>
      cases b
      · exact ih (tailGrid g) s
      · change value (fun i => unit j i + mark js s i) = add (slot j) (selected js s)
        rw [valuePlus,valueUnit (g.2 _ (.head _)),ih (tailGrid g)]

def reserve (x : Atom) (v : Vec) :=
  tab (fun j => mark x.r.extra x.bits j + readV v j)
def free (x : Atom) (v : Vec) :=
  tab (fun j => readV v j - mark x.r.extra x.bits j)
def Covered (x : Atom) (v : Vec) :=
  ∀ j, j ∈ ix → mark x.r.extra x.bits j ≤ readV v j

theorem assigned (x : Atom) (v : Vec) : Covered x (reserve x v) := by
  intro j h
  rw [reserve,tabRead _ h]
  exact Nat.le_add_right _ _

theorem released (x : Atom) {v : Vec} (h : Full v) : free x (reserve x v) = v := by
  refine Eq.trans (tabEq ?_) (readTab v h)
  intro j hj
  rw [reserve,tabRead _ hj,WidthFour.drop]

theorem reserved {x : Atom} {v : Vec} (h : Full v) (c : Covered x v) : reserve x (free x v) = v := by
  refine Eq.trans (tabEq ?_) (readTab v h)
  intro j hj
  rw [free,tabRead _ hj,WidthFour.rejoin (c j hj)]

theorem reserveW {x : Atom} (h : Legal x) (v : Vec) :
    weight (reserve x v) = add (selected x.r.extra x.bits) (weight v) := by
  rw [reserve,weightTab,valuePlus,marked (extraGrid h.1)]; rfl

#print axioms released
#print axioms reserveW
#print axioms assigned
end WidthSix
