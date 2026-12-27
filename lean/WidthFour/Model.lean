set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
namespace WidthFour

structure Box where
  x : Nat
  y : Nat
  z : Nat
  p : Nat
  q : Nat
  r : Nat
  h : Nat
  deriving DecidableEq

def Good (s : Box) : Prop :=
  s.x ≤ s.y ∧ s.y ≤ s.z ∧ s.p ≤ s.q ∧ s.q ≤ s.r ∧ s.r ≤ s.h ∧
  s.x < s.p ∧ s.y < s.q ∧ s.z < s.r
def Poly (n : Nat) := {s : Box // Good s ∧ s.h + 3 = n}

def skip (s : Box) : Nat :=
  (s.p - (s.x+1)) + (s.q - (s.y+1)) + (s.r - (s.z+1))

def mingarc (s : Box) : Nat :=
  if s.p ≤ s.y then
    (s.h - s.p + 2) +
      (if s.q ≤ s.z then s.h - s.q + 1 + (s.h - s.r) else s.h - s.q)
  else if s.p ≤ s.z then s.h - s.p + 1 + (s.h - s.r)
  else s.h - s.p

structure Bag where
  o : Nat
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  w : Nat
  u : Nat
  v : Nat
  d : Nat
  f : Nat
  deriving DecidableEq

def mass (l : Bag) := l.o+l.a+l.b+l.c+l.e+l.w+l.u+l.v+l.d+l.f
def wtQ (l : Bag) := l.a+l.c+l.c+l.w+l.u+l.v+l.v+l.d+l.d+l.d
def wtT (l : Bag) := l.b+l.e+l.e+l.w+l.v+l.u+l.u+l.f+l.f+l.f

def Free (x y : Nat) := x = 0 ∨ y = 0
def Clear (l : Bag) : Prop :=
  Free l.d l.f ∧ Free l.d l.u ∧ Free l.f l.v ∧ Free l.v l.w ∧ Free l.u l.w
def Pentagon (n : Nat) := {l : Bag // Clear l ∧ mass l + 4 = n}
def reflect (l : Bag) : Bag := ⟨l.o,l.b,l.a,l.e,l.c,l.w,l.v,l.u,l.f,l.d⟩

inductive Kind where
  | A | B1 | B2 | C | D

structure Gaps where
  k : Kind
  o : Nat
  a : Nat
  b : Nat
  i : Nat
  j : Nat
  t : Nat
  e : Nat

open Kind

def cut (s : Box) : Gaps :=
  if s.z < s.p then
    ⟨A,s.x,s.y-s.x,s.z-s.y,s.p-(s.z+1),s.q-s.p,s.r-s.q,s.h-s.r⟩
  else if s.y < s.p then
    if s.z < s.q then
      ⟨B1,s.x,s.y-s.x,s.p-(s.y+1),s.z-s.p,s.q-(s.z+1),s.r-s.q,s.h-s.r⟩
    else
      ⟨B2,s.x,s.y-s.x,s.p-(s.y+1),s.q-s.p,s.z-s.q,s.r-(s.z+1),s.h-s.r⟩
  else if s.z < s.q then
    ⟨C,s.x,s.p-(s.x+1),s.y-s.p,s.z-s.y,s.q-(s.z+1),s.r-s.q,s.h-s.r⟩
  else
    ⟨D,s.x,s.p-(s.x+1),s.y-s.p,s.q-(s.y+1),s.z-s.q,s.r-(s.z+1),s.h-s.r⟩

def join (g : Gaps) : Box :=
  let x := g.o
  match g.k with
  | A =>
    let y := x+g.a
    let z := y+g.b
    let p := z+1+g.i
    let q := p+g.j
    let r := q+g.t
    ⟨x,y,z,p,q,r,r+g.e⟩
  | B1 =>
    let y := x+g.a
    let p := y+1+g.b
    let z := p+g.i
    let q := z+1+g.j
    let r := q+g.t
    ⟨x,y,z,p,q,r,r+g.e⟩
  | B2 =>
    let y := x+g.a
    let p := y+1+g.b
    let q := p+g.i
    let z := q+g.j
    let r := z+1+g.t
    ⟨x,y,z,p,q,r,r+g.e⟩
  | C =>
    let p := x+1+g.a
    let y := p+g.b
    let z := y+g.i
    let q := z+1+g.j
    let r := q+g.t
    ⟨x,y,z,p,q,r,r+g.e⟩
  | D =>
    let p := x+1+g.a
    let y := p+g.b
    let q := y+1+g.i
    let z := q+g.j
    let r := z+1+g.t
    ⟨x,y,z,p,q,r,r+g.e⟩

def halves (i : Nat) : Nat × Nat :=
  Nat.rec (0,0) (fun _ p => (p.2,p.1+1)) i

def stage (g : Gaps) : Bag :=
  let m := (halves g.i).1
  match g.k with
  | A => ⟨g.o,g.a,g.e,g.b,0,g.t,0,g.j,g.i,0⟩
  | B1 =>
    if g.i = m+m then ⟨g.o,g.a,m,g.b,g.e,g.t,1,m+g.j,0,0⟩
    else ⟨g.o,g.a,m,g.b,g.e+1,g.t,0,m+1+g.j,0,0⟩
  | B2 =>
    if g.i = m+m then ⟨g.o,g.a,m+g.j,g.b,g.e+1,g.t,0,m,0,0⟩
    else ⟨g.o,g.a,m+1+g.j,g.b,g.e,g.t,1,m,0,0⟩
  | C =>
    if g.j = 0 then ⟨g.o,g.a,g.b,0,g.e,g.i,g.t,0,0,1⟩
    else ⟨g.o,g.a,g.b,0,g.e,g.i,g.t+2,g.j-1,0,0⟩
  | D => ⟨g.o,g.a,g.b,0,g.j,g.i,g.t,0,0,g.e+2⟩

def read (l : Bag) : Gaps :=
  if l.f = 0 then
    if l.u = 0 then
      if l.e = 0 then ⟨A,l.o,l.a,l.c,l.d,l.v,l.w,l.b⟩
      else if l.b < l.v then ⟨B1,l.o,l.a,l.c,l.b+l.b+1,l.v-(l.b+1),l.w,l.e-1⟩
      else ⟨B2,l.o,l.a,l.c,l.v+l.v,l.b-l.v,l.w,l.e-1⟩
    else if l.u = 1 then
      if l.b ≤ l.v then ⟨B1,l.o,l.a,l.c,l.b+l.b,l.v-l.b,l.w,l.e⟩
      else ⟨B2,l.o,l.a,l.c,l.v+l.v+1,l.b-(l.v+1),l.w,l.e⟩
    else ⟨C,l.o,l.a,l.b,l.w,l.v+1,l.u-2,l.e⟩
  else if l.f = 1 then ⟨C,l.o,l.a,l.b,l.w,0,l.u,l.e⟩
  else ⟨D,l.o,l.a,l.b,l.w,l.e,l.u,l.f-2⟩

def move4 (l : Bag) : Bag :=
  if l.u = 0 then l else
  let m := min l.v l.w
  {l with v := l.v-m, w := l.w-m, c := l.c+m, u := l.u+m}

def undo4 (l : Bag) : Bag :=
  if l.u = 0 then l else
  let m := min l.c (l.u-1)
  {l with v := l.v+m, w := l.w+m, c := l.c-m, u := l.u-m}

def moveR (l : Bag) : Bag :=
  let m := min l.v l.w
  {l with v := l.v-m, w := l.w-m, d := l.d+m, e := l.e+m}

def undoR (l : Bag) : Bag :=
  let m := min l.d l.e
  {l with v := l.v+m, w := l.w+m, d := l.d-m, e := l.e-m}

def moveL (l : Bag) : Bag := reflect (moveR (reflect l))
def undoL (l : Bag) : Bag := reflect (undoR (reflect l))

def encode (s : Box) : Bag := moveL (moveR (move4 (stage (cut s))))
def decode (l : Bag) : Box := join (read (undo4 (undoR (undoL l))))
def exchange (s : Box) : Box := decode (reflect (encode s))

#print axioms encode
#print axioms decode
#print axioms exchange
end WidthFour
