namespace WidthFive
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Box where
  x : Nat
  y : Nat
  z : Nat
  v : Nat
  p : Nat
  q : Nat
  r : Nat
  s : Nat
  h : Nat
  deriving DecidableEq

structure Gaps where
  k : Nat
  i0 : Nat
  i1 : Nat
  i2 : Nat
  i3 : Nat
  i4 : Nat
  i5 : Nat
  i6 : Nat
  i7 : Nat
  i8 : Nat
  deriving DecidableEq

structure Bag where
  o : Nat
  a : Nat
  w : Nat
  x : Nat
  A : Nat
  b : Nat
  B : Nat
  C : Nat
  z : Nat
  c : Nat
  e : Nat
  u : Nat
  d : Nat
  f : Nat
  g : Nat
  deriving DecidableEq

structure Tile where
  o : Nat
  a : Nat
  w : Nat
  x : Nat
  b : Nat
  A : Nat
  h : Nat
  r : Nat
  i : Nat
  j : Nat
  deriving DecidableEq

def Good (l : Box) : Prop :=
  ((l.x ≤ l.y) ∧ ((l.y ≤ l.z) ∧ ((l.z ≤ l.v) ∧ ((l.p ≤ l.q) ∧ ((l.q ≤ l.r) ∧ ((l.r ≤ l.s) ∧ ((l.s ≤ l.h) ∧ (((l.x + 1) ≤ l.p) ∧ (((l.y + 1) ≤ l.q) ∧ (((l.z + 1) ≤ l.r) ∧ ((l.v + 1) ≤ l.s)))))))))))

def skip (l : Box) : Nat :=
  ((((l.p - (l.x + 1)) + (l.q - (l.y + 1))) + (l.r - (l.z + 1))) + (l.s - (l.v + 1)))

def mingarc (l : Box) : Nat :=
  if (l.p ≤ l.y) then
    (((l.h - l.p) + 3) + (if (l.q ≤ l.z) then (((l.h - l.q) + 2) + (if (l.r ≤ l.v) then (((l.h - l.r) + 1) + (l.h - l.s)) else (l.h - l.r))) else (if (l.q ≤ l.v) then (((l.h - l.q) + 1) + (l.h - l.s)) else (l.h - l.q))))
  else if (l.p ≤ l.z) then
    (((l.h - l.p) + 2) + (if (l.r ≤ l.v) then (((l.h - l.r) + 1) + (l.h - l.s)) else (l.h - l.r)))
  else if (l.p ≤ l.v) then
    (((l.h - l.p) + 1) + (l.h - l.s))
  else
    (l.h - l.p)

def cut (l : Box) : Gaps :=
  if ((l.y + 1) ≤ l.p) then
    if ((l.z + 1) ≤ l.p) then
      if ((l.v + 1) ≤ l.p) then
        ⟨0,l.x,(l.y - l.x),(l.z - l.y),(l.v - l.z),(l.p - (l.v + 1)),(l.q - l.p),(l.r - l.q),(l.s - l.r),(l.h - l.s)⟩
      else if ((l.v + 1) ≤ l.q) then
        ⟨1,l.x,(l.y - l.x),(l.z - l.y),(l.p - (l.z + 1)),(l.v - l.p),(l.q - (l.v + 1)),(l.r - l.q),(l.s - l.r),(l.h - l.s)⟩
      else if ((l.v + 1) ≤ l.r) then
        ⟨2,l.x,(l.y - l.x),(l.z - l.y),(l.p - (l.z + 1)),(l.q - l.p),(l.v - l.q),(l.r - (l.v + 1)),(l.s - l.r),(l.h - l.s)⟩
      else
        ⟨3,l.x,(l.y - l.x),(l.z - l.y),(l.p - (l.z + 1)),(l.q - l.p),(l.r - l.q),(l.v - l.r),(l.s - (l.v + 1)),(l.h - l.s)⟩
    else if ((l.z + 1) ≤ l.q) then
      if ((l.v + 1) ≤ l.q) then
        ⟨4,l.x,(l.y - l.x),(l.p - (l.y + 1)),(l.z - l.p),(l.v - l.z),(l.q - (l.v + 1)),(l.r - l.q),(l.s - l.r),(l.h - l.s)⟩
      else if ((l.v + 1) ≤ l.r) then
        ⟨5,l.x,(l.y - l.x),(l.p - (l.y + 1)),(l.z - l.p),(l.q - (l.z + 1)),(l.v - l.q),(l.r - (l.v + 1)),(l.s - l.r),(l.h - l.s)⟩
      else
        ⟨6,l.x,(l.y - l.x),(l.p - (l.y + 1)),(l.z - l.p),(l.q - (l.z + 1)),(l.r - l.q),(l.v - l.r),(l.s - (l.v + 1)),(l.h - l.s)⟩
    else if ((l.v + 1) ≤ l.r) then
      ⟨7,l.x,(l.y - l.x),(l.p - (l.y + 1)),(l.q - l.p),(l.z - l.q),(l.v - l.z),(l.r - (l.v + 1)),(l.s - l.r),(l.h - l.s)⟩
    else
      ⟨8,l.x,(l.y - l.x),(l.p - (l.y + 1)),(l.q - l.p),(l.z - l.q),(l.r - (l.z + 1)),(l.v - l.r),(l.s - (l.v + 1)),(l.h - l.s)⟩
  else if ((l.z + 1) ≤ l.q) then
    if ((l.v + 1) ≤ l.q) then
      ⟨9,l.x,(l.p - (l.x + 1)),(l.y - l.p),(l.z - l.y),(l.v - l.z),(l.q - (l.v + 1)),(l.r - l.q),(l.s - l.r),(l.h - l.s)⟩
    else if ((l.v + 1) ≤ l.r) then
      ⟨10,l.x,(l.p - (l.x + 1)),(l.y - l.p),(l.z - l.y),(l.q - (l.z + 1)),(l.v - l.q),(l.r - (l.v + 1)),(l.s - l.r),(l.h - l.s)⟩
    else
      ⟨11,l.x,(l.p - (l.x + 1)),(l.y - l.p),(l.z - l.y),(l.q - (l.z + 1)),(l.r - l.q),(l.v - l.r),(l.s - (l.v + 1)),(l.h - l.s)⟩
  else if ((l.v + 1) ≤ l.r) then
    ⟨12,l.x,(l.p - (l.x + 1)),(l.y - l.p),(l.q - (l.y + 1)),(l.z - l.q),(l.v - l.z),(l.r - (l.v + 1)),(l.s - l.r),(l.h - l.s)⟩
  else
    ⟨13,l.x,(l.p - (l.x + 1)),(l.y - l.p),(l.q - (l.y + 1)),(l.z - l.q),(l.r - (l.z + 1)),(l.v - l.r),(l.s - (l.v + 1)),(l.h - l.s)⟩

def join (l : Gaps) : Box :=
  if (l.k ≤ 0) then
    ⟨l.i0,(l.i0 + l.i1),((l.i0 + l.i1) + l.i2),(((l.i0 + l.i1) + l.i2) + l.i3),(((((l.i0 + l.i1) + l.i2) + l.i3) + l.i4) + 1),((((((l.i0 + l.i1) + l.i2) + l.i3) + l.i4) + 1) + l.i5),(((((((l.i0 + l.i1) + l.i2) + l.i3) + l.i4) + 1) + l.i5) + l.i6),((((((((l.i0 + l.i1) + l.i2) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + l.i7),(((((((((l.i0 + l.i1) + l.i2) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + l.i7) + l.i8)⟩
  else if (l.k ≤ 1) then
    ⟨l.i0,(l.i0 + l.i1),((l.i0 + l.i1) + l.i2),(((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4),((((l.i0 + l.i1) + l.i2) + l.i3) + 1),(((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + 1),((((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + 1) + l.i6),(((((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + 1) + l.i6) + l.i7),((((((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + 1) + l.i6) + l.i7) + l.i8)⟩
  else if (l.k ≤ 2) then
    ⟨l.i0,(l.i0 + l.i1),((l.i0 + l.i1) + l.i2),((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5),((((l.i0 + l.i1) + l.i2) + l.i3) + 1),(((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4),((((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + l.i6) + 1),(((((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + l.i6) + 1) + l.i7),((((((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + l.i6) + 1) + l.i7) + l.i8)⟩
  else if (l.k ≤ 3) then
    ⟨l.i0,(l.i0 + l.i1),((l.i0 + l.i1) + l.i2),(((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + l.i6),((((l.i0 + l.i1) + l.i2) + l.i3) + 1),(((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4),((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5),(((((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + l.i6) + l.i7) + 1),((((((((((l.i0 + l.i1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + l.i6) + l.i7) + 1) + l.i8)⟩
  else if (l.k ≤ 4) then
    ⟨l.i0,(l.i0 + l.i1),((((l.i0 + l.i1) + l.i2) + 1) + l.i3),(((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4),(((l.i0 + l.i1) + l.i2) + 1),(((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + 1),((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + 1) + l.i6),(((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + 1) + l.i6) + l.i7),((((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + 1) + l.i6) + l.i7) + l.i8)⟩
  else if (l.k ≤ 5) then
    ⟨l.i0,(l.i0 + l.i1),((((l.i0 + l.i1) + l.i2) + 1) + l.i3),(((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1) + l.i5),(((l.i0 + l.i1) + l.i2) + 1),((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1),(((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + 1),((((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + 1) + l.i7),(((((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + 1) + l.i7) + l.i8)⟩
  else if (l.k ≤ 6) then
    ⟨l.i0,(l.i0 + l.i1),((((l.i0 + l.i1) + l.i2) + 1) + l.i3),((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1) + l.i5) + l.i6),(((l.i0 + l.i1) + l.i2) + 1),((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1),(((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1) + l.i5),((((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + l.i7) + 1),(((((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + l.i7) + 1) + l.i8)⟩
  else if (l.k ≤ 7) then
    ⟨l.i0,(l.i0 + l.i1),(((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4),((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5),(((l.i0 + l.i1) + l.i2) + 1),((((l.i0 + l.i1) + l.i2) + 1) + l.i3),((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + l.i6) + 1),(((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + l.i6) + 1) + l.i7),((((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + l.i6) + 1) + l.i7) + l.i8)⟩
  else if (l.k ≤ 8) then
    ⟨l.i0,(l.i0 + l.i1),(((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4),((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + 1) + l.i6),(((l.i0 + l.i1) + l.i2) + 1),((((l.i0 + l.i1) + l.i2) + 1) + l.i3),(((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + 1),((((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + 1) + l.i6) + l.i7) + 1),(((((((((((l.i0 + l.i1) + l.i2) + 1) + l.i3) + l.i4) + l.i5) + 1) + l.i6) + l.i7) + 1) + l.i8)⟩
  else if (l.k ≤ 9) then
    ⟨l.i0,(((l.i0 + l.i1) + 1) + l.i2),((((l.i0 + l.i1) + 1) + l.i2) + l.i3),(((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4),((l.i0 + l.i1) + 1),(((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + l.i5) + 1),((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + l.i5) + 1) + l.i6),(((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + l.i5) + 1) + l.i6) + l.i7),((((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + l.i5) + 1) + l.i6) + l.i7) + l.i8)⟩
  else if (l.k ≤ 10) then
    ⟨l.i0,(((l.i0 + l.i1) + 1) + l.i2),((((l.i0 + l.i1) + 1) + l.i2) + l.i3),(((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1) + l.i5),((l.i0 + l.i1) + 1),((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1),(((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + 1),((((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + 1) + l.i7),(((((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + 1) + l.i7) + l.i8)⟩
  else if (l.k ≤ 11) then
    ⟨l.i0,(((l.i0 + l.i1) + 1) + l.i2),((((l.i0 + l.i1) + 1) + l.i2) + l.i3),((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1) + l.i5) + l.i6),((l.i0 + l.i1) + 1),((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1),(((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1) + l.i5),((((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + l.i7) + 1),(((((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + l.i4) + 1) + l.i5) + l.i6) + l.i7) + 1) + l.i8)⟩
  else if (l.k ≤ 12) then
    ⟨l.i0,(((l.i0 + l.i1) + 1) + l.i2),((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4),(((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4) + l.i5),((l.i0 + l.i1) + 1),(((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1),(((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + l.i6) + 1),((((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + l.i6) + 1) + l.i7),(((((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + l.i6) + 1) + l.i7) + l.i8)⟩
  else
    ⟨l.i0,(((l.i0 + l.i1) + 1) + l.i2),((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4),(((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + 1) + l.i6),((l.i0 + l.i1) + 1),(((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1),((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + 1),(((((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + 1) + l.i6) + l.i7) + 1),((((((((((((l.i0 + l.i1) + 1) + l.i2) + l.i3) + 1) + l.i4) + l.i5) + 1) + l.i6) + l.i7) + 1) + l.i8)⟩

def mass (l : Bag) : Nat :=
  ((((((((((((((l.o + l.a) + l.w) + l.x) + l.A) + l.b) + l.B) + l.C) + l.z) + l.c) + l.e) + l.u) + l.d) + l.f) + l.g)

def wtQ (l : Bag) : Nat :=
  (((((((((l.a + l.w) + (2 * l.A)) + (3 * l.B)) + (4 * l.C)) + (2 * l.z)) + l.c) + (3 * l.u)) + (2 * l.d)) + l.f)

def wtT (l : Bag) : Nat :=
  (((((((((l.x + l.w) + (2 * l.b)) + (3 * l.e)) + (4 * l.g)) + (2 * l.c)) + l.z) + (3 * l.f)) + (2 * l.d)) + l.u)

def reflect (l : Bag) : Bag :=
  ⟨l.o,l.x,l.w,l.a,l.b,l.A,l.e,l.g,l.c,l.z,l.B,l.f,l.d,l.u,l.C⟩

def Clear (l : Bag) : Prop :=
  (((l.B = 0) ∨ (l.c = 0)) ∧ (((l.B = 0) ∨ (l.e = 0)) ∧ (((l.B = 0) ∨ (l.g = 0)) ∧ (((l.z = 0) ∨ (l.e = 0)) ∧ (((l.z = 0) ∨ (l.u = 0)) ∧ (((l.z = 0) ∨ (l.d = 0)) ∧ (((l.c = 0) ∨ (l.d = 0)) ∧ (((l.c = 0) ∨ (l.f = 0)) ∧ (((l.C = 0) ∨ (l.e = 0)) ∧ (((l.C = 0) ∨ (l.d = 0)) ∧ (((l.C = 0) ∨ (l.f = 0)) ∧ (((l.C = 0) ∨ (l.g = 0)) ∧ (((l.u = 0) ∨ (l.f = 0)) ∧ (((l.u = 0) ∨ (l.g = 0)) ∧ ((l.d = 0) ∨ (l.g = 0))))))))))))))))

def stage (l : Gaps) : Bag :=
  if (l.k ≤ 0) then
    ⟨l.i0,l.i1,l.i7,l.i8,l.i2,0,l.i3,l.i4,l.i6,0,0,l.i5,0,0,0⟩
  else if (l.k ≤ 1) then
    if ((((2 * ((l.i4 + l.i5) + 1)) + l.i5) % 3) ≤ 0) then
      ⟨l.i0,l.i1,l.i7,((l.i4 + l.i5) - (((2 * ((l.i4 + l.i5) + 1)) + l.i5) / 3)),l.i2,(l.i8 + 1),l.i3,0,l.i6,0,0,(((2 * ((l.i4 + l.i5) + 1)) + l.i5) / 3),0,0,0⟩
    else if ((((2 * ((l.i4 + l.i5) + 1)) + l.i5) % 3) ≤ 1) then
      ⟨l.i0,l.i1,l.i7,((l.i4 + l.i5) - (((2 * ((l.i4 + l.i5) + 1)) + l.i5) / 3)),l.i2,l.i8,l.i3,0,l.i6,1,0,(((2 * ((l.i4 + l.i5) + 1)) + l.i5) / 3),0,0,0⟩
    else
      ⟨l.i0,l.i1,l.i7,((l.i4 + l.i5) - (((2 * ((l.i4 + l.i5) + 1)) + l.i5) / 3)),l.i2,l.i8,l.i3,0,l.i6,0,0,(((2 * ((l.i4 + l.i5) + 1)) + l.i5) / 3),1,0,0⟩
  else if (l.k ≤ 2) then
    if (((((l.i5 + l.i6) + 1) + l.i6) % 3) ≤ 0) then
      ⟨l.i0,l.i1,l.i7,((l.i5 + l.i6) - ((((l.i5 + l.i6) + 1) + l.i6) / 3)),l.i2,(l.i8 + 1),l.i3,0,l.i4,0,0,((((l.i5 + l.i6) + 1) + l.i6) / 3),0,0,0⟩
    else if (((((l.i5 + l.i6) + 1) + l.i6) % 3) ≤ 1) then
      ⟨l.i0,l.i1,l.i7,((l.i5 + l.i6) - ((((l.i5 + l.i6) + 1) + l.i6) / 3)),l.i2,l.i8,l.i3,0,l.i4,1,0,((((l.i5 + l.i6) + 1) + l.i6) / 3),0,0,0⟩
    else
      ⟨l.i0,l.i1,l.i7,((l.i5 + l.i6) - ((((l.i5 + l.i6) + 1) + l.i6) / 3)),l.i2,l.i8,l.i3,0,l.i4,0,0,((((l.i5 + l.i6) + 1) + l.i6) / 3),1,0,0⟩
  else if (l.k ≤ 3) then
    if ((l.i7 % 3) ≤ 0) then
      ⟨l.i0,l.i1,l.i5,((l.i6 + l.i7) - (l.i7 / 3)),l.i2,(l.i8 + 1),l.i3,0,l.i4,0,0,(l.i7 / 3),0,0,0⟩
    else if ((l.i7 % 3) ≤ 1) then
      ⟨l.i0,l.i1,l.i5,((l.i6 + l.i7) - (l.i7 / 3)),l.i2,l.i8,l.i3,0,l.i4,1,0,(l.i7 / 3),0,0,0⟩
    else
      ⟨l.i0,l.i1,l.i5,((l.i6 + l.i7) - (l.i7 / 3)),l.i2,l.i8,l.i3,0,l.i4,0,0,(l.i7 / 3),1,0,0⟩
  else if (l.k ≤ 4) then
    if (((((2 * (l.i4 + l.i5)) + 1) + l.i5) % 3) ≤ 0) then
      ⟨l.i0,l.i1,l.i3,((l.i4 + l.i5) - ((((2 * (l.i4 + l.i5)) + 1) + l.i5) / 3)),l.i2,l.i8,0,0,l.i6,l.i7,1,((((2 * (l.i4 + l.i5)) + 1) + l.i5) / 3),0,0,0⟩
    else if (((((2 * (l.i4 + l.i5)) + 1) + l.i5) % 3) ≤ 1) then
      ⟨l.i0,l.i1,l.i3,((l.i4 + l.i5) - ((((2 * (l.i4 + l.i5)) + 1) + l.i5) / 3)),l.i2,l.i8,0,0,l.i6,l.i7,0,((((2 * (l.i4 + l.i5)) + 1) + l.i5) / 3),0,1,0⟩
    else
      ⟨l.i0,l.i1,l.i3,((l.i4 + l.i5) - (((((2 * (l.i4 + l.i5)) + 1) + l.i5) / 3) + 1)),l.i2,l.i8,0,0,l.i6,(l.i7 + 2),0,((((2 * (l.i4 + l.i5)) + 1) + l.i5) / 3),0,0,0⟩
  else if (l.k ≤ 5) then
    if (((((l.i5 + l.i6) + 2) + l.i6) % 3) ≤ 0) then
      ⟨l.i0,l.i1,l.i3,(((l.i5 + l.i6) + 1) - ((((l.i5 + l.i6) + 2) + l.i6) / 3)),l.i2,l.i8,0,0,l.i4,l.i7,1,((((l.i5 + l.i6) + 2) + l.i6) / 3),0,0,0⟩
    else if (((((l.i5 + l.i6) + 2) + l.i6) % 3) ≤ 1) then
      ⟨l.i0,l.i1,l.i3,(((l.i5 + l.i6) + 1) - ((((l.i5 + l.i6) + 2) + l.i6) / 3)),l.i2,l.i8,0,0,l.i4,l.i7,0,((((l.i5 + l.i6) + 2) + l.i6) / 3),0,1,0⟩
    else
      ⟨l.i0,l.i1,l.i3,(((l.i5 + l.i6) + 1) - (((((l.i5 + l.i6) + 2) + l.i6) / 3) + 1)),l.i2,l.i8,0,0,l.i4,(l.i7 + 2),0,((((l.i5 + l.i6) + 2) + l.i6) / 3),0,0,0⟩
  else if (l.k ≤ 6) then
    ⟨l.i0,l.i1,l.i5,((l.i3 + l.i4) - ((((l.i3 + l.i4) + 1) + l.i4) / 2)),l.i2,l.i6,0,0,((((l.i3 + l.i4) + 1) + l.i4) / 2),l.i7,((l.i8 + 2) - ((((l.i3 + l.i4) + 1) + l.i4) % 2)),0,0,((((l.i3 + l.i4) + 1) + l.i4) % 2),0⟩
  else if (l.k ≤ 7) then
    if ((l.i5 % 3) ≤ 0) then
      ⟨l.i0,l.i1,l.i3,((l.i4 + l.i5) - (l.i5 / 3)),l.i2,l.i8,0,0,l.i6,l.i7,1,(l.i5 / 3),0,0,0⟩
    else if ((l.i5 % 3) ≤ 1) then
      ⟨l.i0,l.i1,l.i3,((l.i4 + l.i5) - (l.i5 / 3)),l.i2,l.i8,0,0,l.i6,l.i7,0,(l.i5 / 3),0,1,0⟩
    else
      ⟨l.i0,l.i1,l.i3,((l.i4 + l.i5) - ((l.i5 / 3) + 1)),l.i2,l.i8,0,0,l.i6,(l.i7 + 2),0,(l.i5 / 3),0,0,0⟩
  else if (l.k ≤ 8) then
    ⟨l.i0,l.i1,l.i3,((l.i4 + l.i5) - (l.i5 / 2)),l.i2,l.i6,0,0,(l.i5 / 2),l.i7,((l.i8 + 2) - (l.i5 % 2)),0,0,(l.i5 % 2),0⟩
  else if (l.k ≤ 9) then
    ⟨l.i0,l.i1,l.i3,l.i2,0,l.i8,0,0,l.i4,l.i7,0,l.i5,l.i6,0,1⟩
  else if (l.k ≤ 10) then
    ⟨l.i0,l.i1,l.i3,l.i2,0,((l.i5 + l.i6) - ((((l.i5 + l.i6) + 1) + l.i6) / 2)),0,0,l.i4,l.i7,((l.i8 + 1) - ((((l.i5 + l.i6) + 1) + l.i6) % 2)),0,((((l.i5 + l.i6) + 1) + l.i6) / 2),((((l.i5 + l.i6) + 1) + l.i6) % 2),1⟩
  else if (l.k ≤ 11) then
    ⟨l.i0,l.i1,l.i3,l.i2,0,((l.i6 + l.i7) - (l.i7 / 2)),0,0,l.i4,l.i5,((l.i8 + 1) - (l.i7 % 2)),0,(l.i7 / 2),(l.i7 % 2),1⟩
  else if (l.k ≤ 12) then
    ⟨l.i0,l.i1,l.i3,l.i2,0,l.i4,0,0,0,l.i5,l.i8,0,(l.i6 + (l.i7 / 2)),(l.i7 % 2),(2 + (l.i7 / 2))⟩
  else
    ⟨l.i0,l.i1,l.i3,l.i2,0,l.i4,0,0,0,l.i5,l.i6,0,(l.i7 / 2),(l.i7 % 2),((l.i8 + 3) + (l.i7 / 2))⟩

def unstage (l : Bag) : Gaps :=
  if (2 ≤ l.g) then
    if (l.g ≤ (l.d + 2)) then
      ⟨12,l.o,l.a,l.x,l.w,l.b,l.c,(l.d - (min l.d (l.g - 2))),(l.f + (2 * (min l.d (l.g - 2)))),l.e⟩
    else
      ⟨13,l.o,l.a,l.x,l.w,l.b,l.c,l.e,(l.f + (2 * (min l.d (l.g - 2)))),(l.g - (3 + (min l.d (l.g - 2))))⟩
  else if (1 ≤ l.g) then
    if (1 ≤ (l.e + l.f)) then
      if (((2 * l.d) + l.f) ≤ (l.b + l.d)) then
        ⟨11,l.o,l.a,l.x,l.w,l.z,l.c,((l.b + l.d) - ((2 * l.d) + l.f)),((2 * l.d) + l.f),((l.e + l.f) - 1)⟩
      else
        ⟨10,l.o,l.a,l.x,l.w,l.z,((l.b + l.d) - (((2 * l.d) + l.f) - ((l.b + l.d) + 1))),(((2 * l.d) + l.f) - ((l.b + l.d) + 1)),l.c,((l.e + l.f) - 1)⟩
    else
      ⟨9,l.o,l.a,l.x,l.w,l.z,l.u,l.d,l.c,l.b⟩
  else if (2 ≤ (l.e + l.f)) then
    if (((2 * l.z) + l.f) ≤ (l.x + l.z)) then
      ⟨8,l.o,l.a,l.A,l.w,((l.x + l.z) - ((2 * l.z) + l.f)),((2 * l.z) + l.f),l.b,l.c,((l.e + l.f) - 2)⟩
    else
      ⟨6,l.o,l.a,l.A,((l.x + l.z) - (((2 * l.z) + l.f) - ((l.x + l.z) + 1))),(((2 * l.z) + l.f) - ((l.x + l.z) + 1)),l.w,l.b,l.c,((l.e + l.f) - 2)⟩
  else if ((1 ≤ (l.e + l.f)) ∨ (2 ≤ l.c)) then
    if ((((3 * l.u) + l.f) + (2 * (1 - (l.e + l.f)))) ≤ ((l.x + l.u) + (1 - (l.e + l.f)))) then
      ⟨7,l.o,l.a,l.A,l.w,(((l.x + l.u) + (1 - (l.e + l.f))) - (((3 * l.u) + l.f) + (2 * (1 - (l.e + l.f))))),(((3 * l.u) + l.f) + (2 * (1 - (l.e + l.f)))),l.z,(l.c - (2 * (1 - (l.e + l.f)))),l.b⟩
    else if ((((3 * l.u) + l.f) + (2 * (1 - (l.e + l.f)))) ≤ (2 * ((l.x + l.u) + (1 - (l.e + l.f))))) then
      ⟨5,l.o,l.a,l.A,l.w,l.z,((((l.x + l.u) + (1 - (l.e + l.f))) - 1) - ((((3 * l.u) + l.f) + (2 * (1 - (l.e + l.f)))) - (((l.x + l.u) + (1 - (l.e + l.f))) + 1))),((((3 * l.u) + l.f) + (2 * (1 - (l.e + l.f)))) - (((l.x + l.u) + (1 - (l.e + l.f))) + 1)),(l.c - (2 * (1 - (l.e + l.f)))),l.b⟩
    else
      ⟨4,l.o,l.a,l.A,l.w,(((l.x + l.u) + (1 - (l.e + l.f))) - ((((3 * l.u) + l.f) + (2 * (1 - (l.e + l.f)))) - ((2 * ((l.x + l.u) + (1 - (l.e + l.f)))) + 1))),((((3 * l.u) + l.f) + (2 * (1 - (l.e + l.f)))) - ((2 * ((l.x + l.u) + (1 - (l.e + l.f)))) + 1)),l.z,(l.c - (2 * (1 - (l.e + l.f)))),l.b⟩
  else if (1 ≤ ((l.b + l.c) + l.d)) then
    if ((((3 * l.u) + l.c) + (2 * l.d)) ≤ (l.x + l.u)) then
      ⟨3,l.o,l.a,l.A,l.B,l.z,l.w,((l.x + l.u) - (((3 * l.u) + l.c) + (2 * l.d))),(((3 * l.u) + l.c) + (2 * l.d)),(l.b - (1 - (l.c + l.d)))⟩
    else if ((((3 * l.u) + l.c) + (2 * l.d)) ≤ ((2 * (l.x + l.u)) + 1)) then
      ⟨2,l.o,l.a,l.A,l.B,l.z,((l.x + l.u) - ((((3 * l.u) + l.c) + (2 * l.d)) - ((l.x + l.u) + 1))),((((3 * l.u) + l.c) + (2 * l.d)) - ((l.x + l.u) + 1)),l.w,(l.b - (1 - (l.c + l.d)))⟩
    else
      ⟨1,l.o,l.a,l.A,l.B,((l.x + l.u) - ((((3 * l.u) + l.c) + (2 * l.d)) - ((2 * (l.x + l.u)) + 2))),((((3 * l.u) + l.c) + (2 * l.d)) - ((2 * (l.x + l.u)) + 2)),l.z,l.w,(l.b - (1 - (l.c + l.d)))⟩
  else
    ⟨0,l.o,l.a,l.A,l.B,l.C,l.u,l.z,l.w,l.x⟩

def m1 (l : Bag) : Bag :=
  ⟨l.o,l.a,l.w,l.x,l.A,(l.b - (min (min l.b l.u) l.z)),(l.B + (min (min l.b l.u) l.z)),l.C,(l.z - (min (min l.b l.u) l.z)),(l.c + (2 * (min (min l.b l.u) l.z))),l.e,(l.u - (min (min l.b l.u) l.z)),l.d,l.f,l.g⟩

def r1 (l : Bag) : Bag :=
  ⟨l.o,l.a,l.w,l.x,l.A,(l.b + (min l.B (l.c / 2))),(l.B - (min l.B (l.c / 2))),l.C,(l.z + (min l.B (l.c / 2))),(l.c - (2 * (min l.B (l.c / 2)))),l.e,(l.u + (min l.B (l.c / 2))),l.d,l.f,l.g⟩

def m2 (l : Bag) : Bag :=
  ⟨l.o,l.a,l.w,l.x,l.A,l.b,l.B,(l.C + (min l.u l.z)),(l.z - (min l.u l.z)),(l.c + (min l.u l.z)),l.e,(l.u - (min l.u l.z)),l.d,l.f,l.g⟩

def r2 (l : Bag) : Bag :=
  ⟨l.o,l.a,l.w,l.x,l.A,l.b,l.B,(l.C - (min l.C l.c)),(l.z + (min l.C l.c)),(l.c - (min l.C l.c)),l.e,(l.u + (min l.C l.c)),l.d,l.f,l.g⟩

def m3 (l : Bag) : Bag :=
  ⟨l.o,l.a,l.w,l.x,l.A,(l.b + (min l.B l.c)),(l.B - (min l.B l.c)),(l.C + (min l.B l.c)),l.z,(l.c - (min l.B l.c)),l.e,l.u,l.d,l.f,l.g⟩

def r3 (l : Bag) : Bag :=
  ⟨l.o,l.a,l.w,l.x,l.A,(l.b - (min l.C l.b)),(l.B + (min l.C l.b)),(l.C - (min l.C l.b)),l.z,(l.c + (min l.C l.b)),l.e,l.u,l.d,l.f,l.g⟩

def gridIn (l : Bag) : Tile :=
  if ((((l.u + l.d) + l.f) + l.g) ≤ 0) then
    ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),(l.z + l.c),l.z⟩
  else if (l.g ≤ 0) then
    if (l.u ≤ 0) then
      ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),l.z,((l.z + l.c) + 1)⟩
    else
      ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),l.z,(((((l.z + l.c) + l.e) + (3 * (((l.u + l.d) + l.f) + l.g))) - 1) - l.f)⟩
  else if (2 ≤ l.g) then
    ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),l.c,((2 * l.d) + l.f)⟩
  else if (1 ≤ l.u) then
    ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),l.z,(((((l.z + l.c) + l.e) + (2 * (((l.u + l.d) + l.f) + l.g))) + l.u) - 2)⟩
  else if ((((l.u + l.d) + l.f) + l.g) ≤ 1) then
    ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),(l.z + l.c),l.z⟩
  else if (1 ≤ l.f) then
    ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),(l.z + l.c),(((2 * (((l.u + l.d) + l.f) + l.g)) + l.z) - 3)⟩
  else
    ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),l.z,((((2 * (((l.u + l.d) + l.f) + l.g)) + l.z) + l.c) - 2)⟩

def edgeIn (l : Bag) : Tile :=
  if ((1 ≤ (((l.u + l.d) + l.f) + l.g)) ∧ ((1 ≤ l.e) ∧ ((1 ≤ l.f) ∨ (l.g ≤ 0)))) then
    ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),0,(((((2 * l.z) + l.c) + (3 * l.u)) + (2 * l.d)) + l.f)⟩
  else
    ⟨l.o,l.a,l.w,l.x,l.b,l.A,((l.z + l.c) + l.e),(((l.u + l.d) + l.f) + l.g),(min ((l.z + l.c) + l.e) (((((2 * l.z) + l.c) + (3 * l.u)) + (2 * l.d)) + l.f)),((((((2 * l.z) + l.c) + (3 * l.u)) + (2 * l.d)) + l.f) - ((l.z + l.c) + l.e))⟩

def finish (l : Bag) : Bag :=
  ⟨l.o,l.a,l.w,l.x,l.A,l.b,(l.B + (min l.z (l.d + (2 * l.u)))),l.C,(l.z - (min l.z (l.d + (2 * l.u)))),l.c,l.e,(l.u - (min l.u (l.f + (min l.z (l.d + (2 * l.u)))))),((l.d + (2 * (min l.u (l.f + (min l.z (l.d + (2 * l.u))))))) - (min l.z (l.d + (2 * l.u)))),((l.f + (min l.z (l.d + (2 * l.u)))) - (min l.u (l.f + (min l.z (l.d + (2 * l.u)))))),l.g⟩

def unfinish (l : Bag) : Bag :=
  ⟨l.o,l.a,l.w,l.x,l.A,l.b,(l.B - (min l.B ((l.d + (2 * l.f)) - 1))),l.C,(l.z + (min l.B ((l.d + (2 * l.f)) - 1))),l.c,l.e,(l.u + ((l.d + (min l.B ((l.d + (2 * l.f)) - 1))) / 2)),((l.d + (min l.B ((l.d + (2 * l.f)) - 1))) % 2),((l.f + ((l.d + (min l.B ((l.d + (2 * l.f)) - 1))) / 2)) - (min l.B ((l.d + (2 * l.f)) - 1))),l.g⟩

def gridOut (l : Tile) : Bag :=
  if (l.r ≤ 0) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,l.j,(l.i - l.j),(l.h - l.i),0,0,0,0⟩
  else if ((l.r ≤ 1) ∧ (l.j ≤ l.i)) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,l.j,(l.i - l.j),(l.h - l.i),0,0,0,1⟩
  else if ((l.r ≤ 1) ∧ ((l.j + 1) ≤ ((l.h + (3 * l.r)) - 1))) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,l.i,(l.j - (l.i + 1)),((l.h + 1) - l.j),0,0,1,0⟩
  else if ((((l.h + (3 * l.r)) - 1) ≤ l.j) ∨ ((2 ≤ l.r) ∧ (((l.h + (3 * l.r)) - 1) ≤ (l.j + 1)))) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,l.i,((l.h + (((l.h + (3 * l.r)) - 1) - l.j)) - (l.i + 1)),(1 - (((l.h + (3 * l.r)) - 1) - l.j)),(l.r - (((l.h + (3 * l.r)) - 1) - l.j)),0,(((l.h + (3 * l.r)) - 1) - l.j),0⟩
  else if ((l.j + 4) ≤ (2 * l.r)) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,0,l.i,(l.h - l.i),0,(l.j / 2),(l.j % 2),(l.r - ((l.j / 2) + (l.j % 2)))⟩
  else if ((l.h + (2 * l.r)) ≤ (l.j + 1)) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,l.i,(l.h - l.i),0,((l.j + 2) - (l.h + (2 * l.r))),(l.r - (1 + ((l.j + 2) - (l.h + (2 * l.r))))),0,1⟩
  else if (((l.j + 3) - (2 * l.r)) ≤ l.i) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,((l.j + 3) - (2 * l.r)),(l.i - ((l.j + 3) - (2 * l.r))),(l.h - l.i),0,(l.r - 2),1,1⟩
  else
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,l.i,(((l.j + 2) - (2 * l.r)) - l.i),(l.h - ((l.j + 2) - (2 * l.r))),0,(l.r - 1),0,1⟩

def edgeOut (l : Tile) : Bag :=
  if (l.r ≤ 0) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,0,(l.i + l.j),(l.h - (l.i + l.j)),0,0,0,0⟩
  else if ((l.i ≤ 0) ∧ ((1 ≤ l.j) ∧ (1 ≤ l.h))) then
    if (((l.i + l.j) + 1) ≤ l.r) then
      ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,0,0,l.h,0,0,(l.i + l.j),(l.r - (l.i + l.j))⟩
    else if (((l.i + l.j) + 1) ≤ (2 * l.r)) then
      ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,0,0,l.h,0,((l.i + l.j) - l.r),((2 * l.r) - (l.i + l.j)),0⟩
    else if (((l.i + l.j) + 1) ≤ (3 * l.r)) then
      ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,0,0,l.h,((l.i + l.j) - (2 * l.r)),((3 * l.r) - (l.i + l.j)),0,0⟩
    else
      ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,0,((l.i + l.j) - (3 * l.r)),((l.h + (3 * l.r)) - (l.i + l.j)),l.r,0,0,0⟩
  else if ((l.i + l.j) ≤ (2 * l.h)) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,((l.i + l.j) - l.h),(min (l.i + l.j) ((2 * l.h) - (l.i + l.j))),(l.h - (l.i + l.j)),0,0,0,l.r⟩
  else if (((l.i + l.j) + 1) ≤ ((2 * l.h) + l.r)) then
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,l.h,0,0,0,0,((l.i + l.j) - (2 * l.h)),((l.r + (2 * l.h)) - (l.i + l.j))⟩
  else
    ⟨l.o,l.a,l.w,l.x,l.A,l.b,0,0,l.h,0,0,(((l.i + l.j) - ((2 * l.h) + l.r)) / 2),(((l.i + l.j) - ((2 * l.h) + l.r)) % 2),(l.r - ((((l.i + l.j) - ((2 * l.h) + l.r)) / 2) + (((l.i + l.j) - ((2 * l.h) + l.r)) % 2))),0⟩

def slide (l : Tile) : Tile :=
  ⟨l.o,l.a,l.w,l.x,l.b,(l.A + (min (min l.i (l.h - l.i)) l.j)),(l.h - (2 * (min (min l.i (l.h - l.i)) l.j))),(l.r + (min (min l.i (l.h - l.i)) l.j)),(l.i - (min (min l.i (l.h - l.i)) l.j)),(l.j - (min (min l.i (l.h - l.i)) l.j))⟩

def unslide (l : Tile) : Tile :=
  if ((1 ≤ l.r) ∧ ((l.r ≤ ((min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2)) + 1)) ∧ ((((min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2)) + 1) ≤ l.A) ∧ (l.j ≤ l.i)))) then
    ⟨l.o,l.a,l.w,l.x,l.b,(l.A - ((min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2)) + 1)),(l.h + (2 * ((min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2)) + 1))),(l.r - ((min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2)) + 1)),(l.i + ((min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2)) + 1)),(l.j + ((min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2)) + 1))⟩
  else
    ⟨l.o,l.a,l.w,l.x,l.b,(l.A - (min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2))),(l.h + (2 * (min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2)))),(l.r - (min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2))),(l.i + (min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2))),(l.j + (min (min l.A (l.r - 1)) ((((l.h + (3 * l.r)) - 1) - l.j) / 2)))⟩

def Valid5 (n : Nat) (s : Box) := Good s ∧ s.h + 4 = n
def Hex5 (n : Nat) (l : Bag) := Clear l ∧ mass l + 5 = n
def NC (n : Nat) := {s : Box // Valid5 n s}
def Hex (n : Nat) := {l : Bag // Hex5 n l}

def simple (l : Bag) := m3 (m2 (m1 l))
def undoSimple (l : Bag) := r1 (r2 (r3 l))
def viaTile (l : Bag) := edgeOut (slide (gridIn l))
def undoTile (l : Bag) := gridOut (unslide (edgeIn l))

def middle (l : Bag) := if 1 ≤ l.e + l.f + l.g then viaTile l else l
def unmiddle (l : Bag) := if 1 ≤ l.e + l.f + l.g then undoTile l else l
def lastMove (l : Bag) := if l.e + l.g ≤ 0 then finish l else l
def undoLast (l : Bag) := if l.e + l.g ≤ 0 then unfinish l else l
def straighten (l : Bag) :=
  if l.d + l.e + l.f + l.g ≤ 0 then simple l else lastMove (middle l)
def undo (l : Bag) :=
  if l.d + l.e + l.f + l.g ≤ 0 then undoSimple l else unmiddle (undoLast l)

def Ψ5 (s : Box) := straighten (stage (cut s))
def Ψ5_inv (l : Bag) := join (unstage (undo l))
def Φ5 (s : Box) := Ψ5_inv (reflect (Ψ5 s))

theorem reflectTwice (l : Bag) : reflect (reflect l) = l := rfl
theorem reflectQ (l : Bag) : wtQ (reflect l) = wtT l := rfl
theorem reflectT (l : Bag) : wtT (reflect l) = wtQ l := rfl
theorem reflectMass (l : Bag) : mass (reflect l) = mass l := by
  dsimp only [mass,reflect]
  simp only [-eq_self,Nat.add_left_comm,Nat.add_comm] <;> rfl
theorem reflectSwap (l : Bag) :
    reflect (reflect l) = l ∧ wtQ (reflect l) = wtT l ∧ wtT (reflect l) = wtQ l :=
  ⟨rfl,rfl,rfl⟩
theorem reflectClear (l : Bag) (h : Clear l) : Clear (reflect l) := by
  obtain ⟨hBc,hBe,hBg,hze,hzu,hzd,hcd,hcf,hCe,hCd,hCf,hCg,huf,hug,hdg⟩ := h
  exact ⟨Or.symm hze, Or.symm hBe, Or.symm hCe, Or.symm hBc, hcf, hcd, hzd, hzu, Or.symm hBg, Or.symm hdg, Or.symm hug, Or.symm hCg, Or.symm huf, Or.symm hCf, Or.symm hCd⟩

theorem reflectValid (n : Nat) (l : Bag) (h : Hex5 n l) : Hex5 n (reflect l) :=
  ⟨reflectClear l h.1,(congrArg (fun x => x+5) (reflectMass l)).trans h.2⟩

theorem automaticZU {d f z u : Nat} (h : 1 ≤ d+f)
    (dz : d=0 ∨ z=0) (fu : f=0 ∨ u=0) : z=0 ∨ u=0 := by
  rcases dz with hd | hz
  · rcases fu with hf | hu
    · rw [hd,hf] at h
      exact (Nat.not_succ_le_zero 0 h).elim
    · exact .inr hu
  · exact .inl hz

#print axioms Ψ5
#print axioms Ψ5_inv
#print axioms Φ5
#print axioms reflectSwap
#print axioms reflectValid
#print axioms automaticZU
end WidthFive
