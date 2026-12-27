import WidthSix.Chain
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Lin
def col (k x t : Nat) := k*x+t
theorem var (x : Nat) : x = col 1 x 0 := (Nat.one_mul x).symm
theorem mul (x k : Nat) : x*k = col k x 0 := Nat.mul_comm x k
theorem num (k : Nat) : k = k := rfl
theorem cat {a b x y t : Nat} (p : a=x) (q : b=y) (h : x+y=t) : a+b=t := by rw [p,q,h]
theorem lef {a b k x t : Nat} (h : a+b=t) :
    col k x a+b=col k x t := (Nat.add_assoc _ _ _).trans (congrArg (_ + ·) h)
theorem rig {a b k x t : Nat} (h : a+b=t) :
    a+col k x b=col k x t := (Nat.add_left_comm _ _ _).trans (congrArg (_ + ·) h)
theorem two {a b k j x t : Nat} (h : a+b=t) :
    col k x a+col j x b=col (k+j) x t := by
  unfold col
  rw [dist,← h,Nat.add_assoc,Nat.add_left_comm a,Nat.add_assoc (k*x)]
theorem eq {a b t : Nat} (p : a=t) (q : b=t) : a=b := p.trans q.symm
theorem sub {a b d t : Nat} (p : a+d=t) (q : b=t) : b-a=d := by
  rw [q,← p,WidthFour.drop]
theorem sumEq {a b x y : Nat} (p : a=x) (q : b=y) : a+b=x+y := by rw [p,q]
theorem bridge {a b x t : Nat} (p : a=x) (q : x=t) (r : b=t) : a=b :=
  p.trans (q.trans r.symm)
theorem yes {A : Type} {p : Prop} [Decidable p] {a b x : A} (h : p) (e : a=x) :
    (if p then a else b) = x := (ite_eq_left h).trans e
theorem no {A : Type} {p : Prop} [Decidable p] {a b x : A} (h : ¬p) (e : b=x) :
    (if p then a else b) = x := (ite_eq_right h).trans e
theorem move {a b u : Nat} (h : a ≤ b) (e : u=a) : u+(b-a)=b := by rw [e,WidthFour.rejoin h]
theorem move1 {a b u : Nat} (h : a+1 ≤ b) (e : u=a) : u+1+(b-(a+1))=b := by rw [e,WidthFour.rejoin h]
end Lin

def point (r : Row) (v : Vec) : State := ⟨⟨r,blanks r.extra⟩,v⟩
theorem pointOK {r : Row} {v : Vec} (m : r ∈ rows) (f : Full v) : OK (point r v) := by
  refine ⟨⟨m,mapLength _ _⟩,f,?_⟩
  intro j _
  change mark r.extra (blanks r.extra) j ≤ _
  rw [zeroMarks]; exact Nat.zero_le _

def clearV (js : List Nat) (v : Vec) :=
  tab (fun j => if every js (fun k => decide (k ≠ j)) then readV v j else 0)

theorem memOr (i : Nat) (js : List Nat) : i ∈ js ∨ (i ∈ js → False) := by
  induction js with
  | nil => exact .inr (fun m => by cases m)
  | cons j js ih =>
    by_cases e : i = j
    · cases e; exact .inl (.head _)
    · exact ih.elim (fun m => .inl (.tail _ m))
        (fun n => .inr (fun m => n ((mcons m).resolve_left e)))
theorem cleared {v : Vec} (h : Full v) {js : List Nat} (q : quiet v js = true) :
    clearV js v = v := by
  refine (tabEq ?_).trans (readTab v h)
  intro i _
  rcases memOr i js with e | e
  · have ne : ¬ every js (fun k => decide (k ≠ i)) = true :=
      fun u => of_decide_eq_true (eAll u e) rfl
    rw [ite_eq_right ne]
    exact (of_decide_eq_true (eAll q e)).symm
  · have ok : every js (fun k => decide (k ≠ i)) = true := by
      clear q
      induction js with
      | nil => rfl
      | cons j js ih =>
        change (decide (j ≠ i) && every js (fun k => decide (k ≠ i))) = true
        have d : j ≠ i := fun t => e (t ▸ List.Mem.head js)
        rw [decide_eq_true d,ih (fun m => e (.tail _ m))]
        rfl
    exact ite_eq_left ok

#print axioms cleared
#print axioms pointOK
#print axioms Lin.two
end WidthSix
