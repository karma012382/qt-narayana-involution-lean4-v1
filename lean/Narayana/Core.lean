import WidthSix.Lists
import WidthFour.NatTools
import WidthFour.Summation

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

structure Wt where
  d : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

def zeroW : Wt := ⟨0,0,0⟩
def add (u v : Wt) : Wt := ⟨u.d+v.d,u.a+v.a,u.b+v.b⟩
def flip (v : Wt) : Wt := ⟨v.d,v.b,v.a⟩
def turn (p : Bool) (v : Wt) : Wt := if p then flip v else v

structure Line where
  word : List Bool
  base : Wt
  inside : List Nat
  extra : List Nat
  deriving DecidableEq

structure Table where
  dirs : List (Nat × Nat)
  mirror : List Nat
  lines : List Line
  deriving DecidableEq

structure Atom where
  r : Line
  bits : Bits
  deriving DecidableEq

structure State where
  x : Atom
  v : Vec
  deriving DecidableEq

def pick {A : Type} (d : A) (xs : List A) (n : Nat) : A :=
  xs.foldr (fun a f i => Nat.casesOn i a f) (fun _ => d) n
def seq (n : Nat) : List Nat := Nat.rec [] (fun _ xs => 0::xs.map Nat.succ) n

def Table.size (T : Table) : Nat := T.dirs.length
def Table.ix (T : Table) : List Nat := seq T.size
def Table.slot (T : Table) (j : Nat) : Wt := ⟨1,(pick (0,0) T.dirs j).1,(pick (0,0) T.dirs j).2⟩
def Table.mir (T : Table) (j : Nat) : Nat := readV T.mirror j

def odd (s : Bits) : Bool := s.foldr (fun b p => if b then !p else p) false
def selected (T : Table) (js : List Nat) (s : Bits) : Wt :=
  List.foldr (fun j f t => match t with
    | [] => zeroW
    | b::bs => if b then add (T.slot j) (f bs) else f bs)
    (fun _ => zeroW) js s

def raw (T : Table) (x : Atom) : Wt := add x.r.base (selected T x.r.extra x.bits)
def label (T : Table) (x : Atom) : Wt := turn (odd x.bits) (raw T x)

def tog (z : State) : State := ⟨⟨z.x.r,toggle z.v z.x.r.extra z.x.bits⟩,z.v⟩
theorem tog_tog (z : State) : tog (tog z) = z := by
  unfold tog; dsimp only
  rw [toggle_twice]

def rest (z : State) : Bool := every z.x.r.extra (fun j => decide (readV z.v j = 0))
def walk (M : State → State) (fuel : Nat) (x : State) : State :=
  Nat.rec M (fun _ f a => if rest (M a) then M a else f (tog (M a))) fuel x
theorem walk_stop (M : State → State) (n : Nat) {x : State} (h : rest (M x) = true) :
    walk M (n+1) x = M x := ite_eq_left h
theorem walk_step (M : State → State) (n : Nat) {x : State} (h : rest (M x) = false) :
    walk M (n+1) x = walk M n (tog (M x)) := by
  change (if rest (M x) then M x else walk M n (tog (M x))) = _
  rw [h]; rfl

#print axioms tog_tog
#print axioms walk_stop
#print axioms walk_step
#print axioms instDecidableEqState
end Narayana
