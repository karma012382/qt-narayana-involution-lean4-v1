import WidthFour.Model

set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
namespace WidthFour
structure Arcs where
  x : Nat
  y : Nat
  z : Nat
  i : Nat
  j : Nat
  k : Nat
  deriving DecidableEq

def Partition (n : Nat) (s : Arcs) : Prop :=
  0 < s.x ∧ s.x < s.y ∧ s.y < s.z ∧
  s.x < s.i ∧ s.y < s.j ∧ s.z < s.k ∧
  s.i ≤ n ∧ s.j ≤ n ∧ s.k ≤ n ∧
  (s.i ≤ s.y ∨ s.j < s.i) ∧ (s.i ≤ s.z ∨ s.k < s.i) ∧ (s.j ≤ s.z ∨ s.k < s.j)

def NC (n : Nat) := {s : Arcs // Partition n s}

def matchEnds (x y z p q r : Nat) : Arcs :=
  if z < p then ⟨x,y,z,r,q,p⟩
  else if y < p then
    if z < q then ⟨x,y,z,r,p,q⟩ else ⟨x,y,z,q,p,r⟩
  else if z < q then ⟨x,y,z,p,r,q⟩ else ⟨x,y,z,p,q,r⟩

def links (s : Box) := matchEnds (s.x+1) (s.y+2) (s.z+3) (s.p+1) (s.q+2) (s.r+3)

def shift (n : Nat) (s : Arcs) (p q r : Nat) : Box :=
  ⟨s.x-1,s.y-2,s.z-3,p-1,q-2,r-3,n-3⟩

def coords (n : Nat) (s : Arcs) : Box :=
  if s.i < s.j then
    if s.j < s.k then shift n s s.i s.j s.k else shift n s s.i s.k s.j
  else if s.i < s.k then shift n s s.j s.i s.k
  else if s.j < s.k then shift n s s.j s.k s.i else shift n s s.k s.j s.i

def arcSkip (s : Arcs) := (s.i-(s.x+1)) + (s.j-(s.y+1)) + (s.k-(s.z+1))

def insertHole (x r : Nat) : Nat := if x ≤ r then r+1 else r
def maximumAt (s : Arcs) (r : Nat) : Nat :=
  insertHole s.z (insertHole s.y (insertHole s.x r))

def arcMingarc (n : Nat) (s : Arcs) : Nat :=
  let c := coords n s
  let i := maximumAt s c.p
  let j := maximumAt s c.q
  let k := maximumAt s c.r
  if i < s.y then (n-i) + (if j < s.z then n-j + (n-k) else n-j)
  else if i < s.z then n-i + (n-k) else n-i

def phi (n : Nat) (s : Arcs) := encode (coords n s)
def psi (l : Bag) := links (decode l)
def tau (n : Nat) (s : Arcs) := psi (reflect (phi n s))

#print axioms tau
#print axioms arcMingarc
end WidthFour
