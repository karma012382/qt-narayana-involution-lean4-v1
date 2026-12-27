import WidthFive.Certificate
namespace WidthFive
set_option maxHeartbeats 1000000

def Row (l : Gaps) : Prop :=
  (l.k ≤ 13)

def Tiny (l : Bag) : Prop :=
  (((((l.d + l.e) + l.f) + l.g) = 0) ∧ (((l.C ≤ 0) ∨ (l.b ≤ 0)) ∧ (((l.C ≤ 0) ∨ (l.c ≤ 0)) ∧ ((l.B ≤ 0) ∨ (l.c ≤ 1)))))

def Tiny1 (l : Bag) : Prop :=
  (((((l.d + l.e) + l.f) + l.g) = 0) ∧ (((l.C ≤ 0) ∨ (l.b ≤ 0)) ∧ (((l.C ≤ 0) ∨ (l.c ≤ 0)) ∧ ((l.b ≤ 0) ∨ ((l.u ≤ 0) ∨ (l.z ≤ 0))))))

def Tiny2 (l : Bag) : Prop :=
  (((((l.d + l.e) + l.f) + l.g) = 0) ∧ (((l.C ≤ 0) ∨ (l.b ≤ 0)) ∧ ((l.u ≤ 0) ∨ (l.z ≤ 0))))

def Tiny3 (l : Bag) : Prop :=
  (((((l.d + l.e) + l.f) + l.g) = 0) ∧ (((l.B ≤ 0) ∨ (l.c ≤ 0)) ∧ ((l.u ≤ 0) ∨ (l.z ≤ 0))))

def Fixed (l : Bag) : Prop :=
  ((((((l.C + l.c) + l.e) + l.f) + l.g) = 0) ∧ (l.d = 1))

def Source (l : Bag) : Prop :=
  (((l.B + l.C) = 0) ∧ ((((l.g + l.d) = 0) ∧ ((l.e + l.f) = 1)) ∨ (((((l.g + l.d) + l.u) = 0) ∧ ((2 ≤ (l.e + l.f)) ∧ (l.f ≤ 1))) ∨ (((((l.A + l.e) + l.f) = 0) ∧ (l.g = 1)) ∨ ((((l.A + l.u) = 0) ∧ ((l.g = 1) ∧ ((1 ≤ (l.e + l.f)) ∧ (l.f ≤ 1)))) ∨ ((((l.A + l.u) + l.z) = 0) ∧ ((2 ≤ l.g) ∧ (l.f ≤ 1))))))))

def Raw (l : Bag) : Prop :=
  ((((((l.d + l.e) + l.f) + l.g) = 0) ∧ (((l.C ≤ 0) ∨ (l.b ≤ 0)) ∧ (((l.C ≤ 0) ∨ (l.c ≤ 0)) ∧ ((l.B ≤ 0) ∨ (l.c ≤ 1))))) ∨ (((((((l.C + l.c) + l.e) + l.f) + l.g) = 0) ∧ (l.d = 1)) ∨ (((l.B + l.C) = 0) ∧ ((((l.g + l.d) = 0) ∧ ((l.e + l.f) = 1)) ∨ (((((l.g + l.d) + l.u) = 0) ∧ ((2 ≤ (l.e + l.f)) ∧ (l.f ≤ 1))) ∨ (((((l.A + l.e) + l.f) = 0) ∧ (l.g = 1)) ∨ ((((l.A + l.u) = 0) ∧ ((l.g = 1) ∧ ((1 ≤ (l.e + l.f)) ∧ (l.f ≤ 1)))) ∨ ((((l.A + l.u) + l.z) = 0) ∧ ((2 ≤ l.g) ∧ (l.f ≤ 1))))))))))

def Tall (l : Bag) : Prop :=
  (((l.C + l.B) = 0) ∧ ((((l.g + l.z) = 0) ∧ ((1 ≤ l.e) ∧ (((l.c ≤ 0) ∨ (l.d ≤ 0)) ∧ (((l.c ≤ 0) ∨ (l.f ≤ 0)) ∧ ((l.u ≤ 0) ∨ (l.f ≤ 0)))))) ∨ (((l.u + l.d) = 0) ∧ ((1 ≤ l.g) ∧ (((l.z ≤ 0) ∨ (l.e ≤ 0)) ∧ ((l.c ≤ 0) ∨ (l.f ≤ 0)))))))

def Target (l : Bag) : Prop :=
  (((((((l.B + l.C) + l.c) + l.e) + l.g) = 0) ∧ ((1 ≤ l.f) ∧ (l.d ≤ 1))) ∨ (((l.C + l.B) = 0) ∧ ((((l.g + l.z) = 0) ∧ ((1 ≤ l.e) ∧ (((l.c ≤ 0) ∨ (l.d ≤ 0)) ∧ (((l.c ≤ 0) ∨ (l.f ≤ 0)) ∧ ((l.u ≤ 0) ∨ (l.f ≤ 0)))))) ∨ (((l.u + l.d) = 0) ∧ ((1 ≤ l.g) ∧ (((l.z ≤ 0) ∨ (l.e ≤ 0)) ∧ ((l.c ≤ 0) ∨ (l.f ≤ 0))))))))

def Mid (l : Bag) : Prop :=
  (((((l.C + l.c) + l.e) + l.g) = 0) ∧ ((1 ≤ (l.d + l.f)) ∧ ((l.d ≤ 1) ∧ ((l.B ≤ 0) ∨ (l.f ≤ 0)))))

def EndDF (l : Bag) : Prop :=
  (((((l.C + l.c) + l.e) + l.g) = 0) ∧ ((1 ≤ (l.d + l.f)) ∧ (((l.d ≤ 0) ∨ (l.z ≤ 0)) ∧ ((l.f ≤ 0) ∨ (l.u ≤ 0)))))

def Start (l : Tile) : Prop :=
  (((l.r ≤ 0) ∧ ((l.j ≤ l.i) ∧ ((l.i + 1) ≤ l.h))) ∨ (((1 ≤ l.r) ∧ ((l.i ≤ l.h) ∧ (((l.j + 1) ≤ (l.h + (3 * l.r))) ∧ (((l.i + l.j) + 2) ≤ ((2 * l.h) + (3 * l.r)))))) ∧ ((l.A ≤ 0) ∨ (((l.r ≤ 1) ∧ ((l.i + 1) ≤ l.j)) ∨ ((2 ≤ l.r) ∧ ((l.h + (3 * l.r)) ≤ (l.j + 2)))))))

def Edge (l : Tile) : Prop :=
  ((((l.r ≤ 0) ∧ ((l.j ≤ l.i) ∧ ((l.i + 1) ≤ l.h))) ∧ (l.j ≤ 0)) ∨ (((1 ≤ l.r) ∧ ((l.i ≤ l.h) ∧ (((l.j + 1) ≤ (l.h + (3 * l.r))) ∧ (((l.i + l.j) + 2) ≤ ((2 * l.h) + (3 * l.r)))))) ∧ ((l.j ≤ 0) ∨ ((l.i ≤ 0) ∨ (l.i = l.h)))))

def tmass (l : Tile) : Nat :=
  (((((((l.o + l.a) + l.w) + l.x) + l.b) + l.A) + l.h) + l.r)

def tq (l : Tile) : Nat :=
  ((((l.a + l.w) + (2 * l.A)) + l.i) + l.j)

def tt (l : Tile) : Nat :=
  (((l.x + l.w) + (2 * l.b)) + (((3 * l.h) + (4 * l.r)) - (l.i + l.j)))

theorem extBox {l r : Box}
    (h0 : l.x=r.x)
    (h1 : l.y=r.y)
    (h2 : l.z=r.z)
    (h3 : l.v=r.v)
    (h4 : l.p=r.p)
    (h5 : l.q=r.q)
    (h6 : l.r=r.r)
    (h7 : l.s=r.s)
    (h8 : l.h=r.h) : l = r := by
  cases l; cases r
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8]

theorem extGaps {l r : Gaps}
    (h0 : l.k=r.k)
    (h1 : l.i0=r.i0)
    (h2 : l.i1=r.i1)
    (h3 : l.i2=r.i2)
    (h4 : l.i3=r.i3)
    (h5 : l.i4=r.i4)
    (h6 : l.i5=r.i5)
    (h7 : l.i6=r.i6)
    (h8 : l.i7=r.i7)
    (h9 : l.i8=r.i8) : l = r := by
  cases l; cases r
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

theorem extBag {l r : Bag}
    (h0 : l.o=r.o)
    (h1 : l.a=r.a)
    (h2 : l.w=r.w)
    (h3 : l.x=r.x)
    (h4 : l.A=r.A)
    (h5 : l.b=r.b)
    (h6 : l.B=r.B)
    (h7 : l.C=r.C)
    (h8 : l.z=r.z)
    (h9 : l.c=r.c)
    (h10 : l.e=r.e)
    (h11 : l.u=r.u)
    (h12 : l.d=r.d)
    (h13 : l.f=r.f)
    (h14 : l.g=r.g) : l = r := by
  cases l; cases r
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]

theorem extTile {l r : Tile}
    (h0 : l.o=r.o)
    (h1 : l.a=r.a)
    (h2 : l.w=r.w)
    (h3 : l.x=r.x)
    (h4 : l.b=r.b)
    (h5 : l.A=r.A)
    (h6 : l.h=r.h)
    (h7 : l.r=r.r)
    (h8 : l.i=r.i)
    (h9 : l.j=r.j) : l = r := by
  cases l; cases r
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

def Weight (l r : Bag) := mass l = mass r ∧ wtQ l = wtQ r ∧ wtT l = wtT r
def Weighs (l : Bag) (s : Box) := mass l + 1 = s.h ∧ wtQ l = skip s ∧ wtT l = mingarc s
def TileWeight (l : Bag) (v : Tile) := mass l = tmass v ∧ wtQ l = tq v ∧ wtT l = tt v
def SlideWeight (l v : Tile) := tmass l = tmass v ∧ tq l = tq v ∧ tt l = tt v

#print axioms extBag
end WidthFive
