import WidthSix.Toggle
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure W where
  d : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

def zeroW : W := ⟨0,0,0⟩
def add (u v : W) : W := ⟨u.d+v.d,u.a+v.a,u.b+v.b⟩
def flip (v : W) : W := ⟨v.d,v.b,v.a⟩
def turn (p : Bool) (v : W) : W := if p then flip v else v

def slot (j : Nat) : W :=
  let x := List.foldr (fun (a : Nat × Nat) f (i : Nat) => Nat.casesOn i a f)
    (fun _ => (0,0)) weights29 j
  ⟨1,x.1,x.2⟩

structure Row where
  base : W
  extra : List Nat
  inside : List Nat
  deriving DecidableEq

structure Atom where
  r : Row
  bits : Bits
  deriving DecidableEq

def odd (s : Bits) : Bool :=
  s.foldr (fun b p => if b then !p else p) false

def selected (js : List Nat) (s : Bits) : W :=
  List.foldr (fun j f t => match t with
    | [] => zeroW
    | b::bs => if b then add (slot j) (f bs) else f bs)
    (fun _ => zeroW) js s

def raw (x : Atom) := add x.r.base (selected x.r.extra x.bits)
def label (x : Atom) := turn (odd x.bits) (raw x)

theorem plusL (u : W) : add zeroW u = u := by
  unfold add zeroW
  dsimp only
  rw [Nat.zero_add,Nat.zero_add,Nat.zero_add]
theorem plusR (u : W) : add u zeroW = u := rfl
theorem plusC (u v : W) : add u v = add v u := by
  unfold add
  rw [Nat.add_comm u.d,Nat.add_comm u.a,Nat.add_comm u.b]
theorem plusA (u v w : W) : add (add u v) w = add u (add v w) := by
  unfold add
  dsimp only
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
theorem plusX (u v w : W) : add u (add v w) = add v (add u w) := by
  rw [← plusA,plusC u,plusA]

theorem flip_flip (u : W) : flip (flip u) = u := rfl
theorem turn_add (p : Bool) (u v : W) : turn p (add u v) = add (turn p u) (turn p v) := by
  cases p <;> rfl
theorem turn_turn (p : Bool) (u : W) : turn p (turn p u) = u := by cases p <;> rfl

def cap := 16777216
def index (u : W) := u.d + 23 * (u.a + 44 * u.b)
def mono (p : Bool) (u : W) := cap ^ index (turn p u)
def pair (p : Bool) (js : List Nat) : Nat × Nat :=
  js.foldr (fun j v =>
    (v.1 + mono p (slot j) * v.2, v.2 + mono p (slot j) * v.1)) (1,0)
def packRow (p : Bool) (r : Row) :=
  mono p r.base * (pair p r.extra).1 + mono (!p) r.base * (pair (!p) r.extra).2
def pack (p : Bool) (rs : List Row) := rs.foldr (fun r z => packRow p r + z) 0

#print axioms pack
#print axioms label
#print axioms instDecidableEqAtom
end WidthSix
