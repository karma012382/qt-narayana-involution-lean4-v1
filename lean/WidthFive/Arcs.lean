import WidthFive.Domains
namespace WidthFive
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000

structure Arcs where
  x : Nat
  y : Nat
  z : Nat
  v : Nat
  j1 : Nat
  j2 : Nat
  j3 : Nat
  j4 : Nat
  n : Nat
  deriving DecidableEq

def Part (l : Arcs) : Prop :=
  ((1 ≤ l.x) ∧ (((l.x + 1) ≤ l.y) ∧ (((l.y + 1) ≤ l.z) ∧ (((l.z + 1) ≤ l.v) ∧ (((l.x + 1) ≤ l.j1) ∧ (((l.y + 1) ≤ l.j2) ∧ (((l.z + 1) ≤ l.j3) ∧ (((l.v + 1) ≤ l.j4) ∧ ((l.j1 ≤ l.n) ∧ ((l.j2 ≤ l.n) ∧ ((l.j3 ≤ l.n) ∧ ((l.j4 ≤ l.n) ∧ (((l.j1 ≤ l.y) ∨ ((l.j2 + 1) ≤ l.j1)) ∧ (((l.j1 ≤ l.z) ∨ ((l.j3 + 1) ≤ l.j1)) ∧ (((l.j1 ≤ l.v) ∨ ((l.j4 + 1) ≤ l.j1)) ∧ (((l.j2 ≤ l.z) ∨ ((l.j3 + 1) ≤ l.j2)) ∧ (((l.j2 ≤ l.v) ∨ ((l.j4 + 1) ≤ l.j2)) ∧ ((l.j3 ≤ l.v) ∨ ((l.j4 + 1) ≤ l.j3)))))))))))))))))))

def links (l : Box) : Arcs :=
  if (((l.y + 2) + 1) ≤ (l.p + 1)) then
    if (((l.z + 3) + 1) ≤ (l.p + 1)) then
      if (((l.v + 4) + 1) ≤ (l.p + 1)) then
        ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.s + 4),(l.r + 3),(l.q + 2),(l.p + 1),(l.h + 4)⟩
      else if (((l.v + 4) + 1) ≤ (l.q + 2)) then
        ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.s + 4),(l.r + 3),(l.p + 1),(l.q + 2),(l.h + 4)⟩
      else if (((l.v + 4) + 1) ≤ (l.r + 3)) then
        ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.s + 4),(l.q + 2),(l.p + 1),(l.r + 3),(l.h + 4)⟩
      else
        ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.r + 3),(l.q + 2),(l.p + 1),(l.s + 4),(l.h + 4)⟩
    else if (((l.z + 3) + 1) ≤ (l.q + 2)) then
      if (((l.v + 4) + 1) ≤ (l.q + 2)) then
        ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.s + 4),(l.p + 1),(l.r + 3),(l.q + 2),(l.h + 4)⟩
      else if (((l.v + 4) + 1) ≤ (l.r + 3)) then
        ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.s + 4),(l.p + 1),(l.q + 2),(l.r + 3),(l.h + 4)⟩
      else
        ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.r + 3),(l.p + 1),(l.q + 2),(l.s + 4),(l.h + 4)⟩
    else if (((l.v + 4) + 1) ≤ (l.r + 3)) then
      ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.q + 2),(l.p + 1),(l.s + 4),(l.r + 3),(l.h + 4)⟩
    else
      ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.q + 2),(l.p + 1),(l.r + 3),(l.s + 4),(l.h + 4)⟩
  else if (((l.z + 3) + 1) ≤ (l.q + 2)) then
    if (((l.v + 4) + 1) ≤ (l.q + 2)) then
      ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.p + 1),(l.s + 4),(l.r + 3),(l.q + 2),(l.h + 4)⟩
    else if (((l.v + 4) + 1) ≤ (l.r + 3)) then
      ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.p + 1),(l.s + 4),(l.q + 2),(l.r + 3),(l.h + 4)⟩
    else
      ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.p + 1),(l.r + 3),(l.q + 2),(l.s + 4),(l.h + 4)⟩
  else if (((l.v + 4) + 1) ≤ (l.r + 3)) then
    ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.p + 1),(l.q + 2),(l.s + 4),(l.r + 3),(l.h + 4)⟩
  else
    ⟨(l.x + 1),(l.y + 2),(l.z + 3),(l.v + 4),(l.p + 1),(l.q + 2),(l.r + 3),(l.s + 4),(l.h + 4)⟩

def coords (l : Arcs) : Box :=
  if ((l.y + 1) ≤ l.j1) then
    if ((l.z + 1) ≤ l.j2) then
      if ((l.v + 1) ≤ l.j3) then
        ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j4 - 1),(l.j3 - 2),(l.j2 - 3),(l.j1 - 4),(l.n - 4)⟩
      else if ((l.v + 1) ≤ l.j2) then
        ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j3 - 1),(l.j4 - 2),(l.j2 - 3),(l.j1 - 4),(l.n - 4)⟩
      else if ((l.v + 1) ≤ l.j1) then
        ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j3 - 1),(l.j2 - 2),(l.j4 - 3),(l.j1 - 4),(l.n - 4)⟩
      else
        ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j3 - 1),(l.j2 - 2),(l.j1 - 3),(l.j4 - 4),(l.n - 4)⟩
    else if ((l.z + 1) ≤ l.j1) then
      if ((l.v + 1) ≤ l.j3) then
        ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j2 - 1),(l.j4 - 2),(l.j3 - 3),(l.j1 - 4),(l.n - 4)⟩
      else if ((l.v + 1) ≤ l.j1) then
        ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j2 - 1),(l.j3 - 2),(l.j4 - 3),(l.j1 - 4),(l.n - 4)⟩
      else
        ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j2 - 1),(l.j3 - 2),(l.j1 - 3),(l.j4 - 4),(l.n - 4)⟩
    else if ((l.v + 1) ≤ l.j3) then
      ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j2 - 1),(l.j1 - 2),(l.j4 - 3),(l.j3 - 4),(l.n - 4)⟩
    else
      ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j2 - 1),(l.j1 - 2),(l.j3 - 3),(l.j4 - 4),(l.n - 4)⟩
  else if ((l.z + 1) ≤ l.j2) then
    if ((l.v + 1) ≤ l.j3) then
      ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j1 - 1),(l.j4 - 2),(l.j3 - 3),(l.j2 - 4),(l.n - 4)⟩
    else if ((l.v + 1) ≤ l.j2) then
      ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j1 - 1),(l.j3 - 2),(l.j4 - 3),(l.j2 - 4),(l.n - 4)⟩
    else
      ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j1 - 1),(l.j3 - 2),(l.j2 - 3),(l.j4 - 4),(l.n - 4)⟩
  else if ((l.v + 1) ≤ l.j3) then
    ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j1 - 1),(l.j2 - 2),(l.j4 - 3),(l.j3 - 4),(l.n - 4)⟩
  else
    ⟨(l.x - 1),(l.y - 2),(l.z - 3),(l.v - 4),(l.j1 - 1),(l.j2 - 2),(l.j3 - 3),(l.j4 - 4),(l.n - 4)⟩

def arcSkip (l : Arcs) : Nat :=
  ((((l.j1 - (l.x + 1)) + (l.j2 - (l.y + 1))) + (l.j3 - (l.z + 1))) + (l.j4 - (l.v + 1)))

theorem extArcs {l r : Arcs}
    (h0 : l.x=r.x)
    (h1 : l.y=r.y)
    (h2 : l.z=r.z)
    (h3 : l.v=r.v)
    (h4 : l.j1=r.j1)
    (h5 : l.j2=r.j2)
    (h6 : l.j3=r.j3)
    (h7 : l.j4=r.j4)
    (h8 : l.n=r.n) : l = r := by
  cases l; cases r
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8]

def Partition (n : Nat) (l : Arcs) := Part l ∧ l.n = n
def Diagram (n : Nat) := {l : Arcs // Partition n l}

#print axioms links
#print axioms coords
end WidthFive
