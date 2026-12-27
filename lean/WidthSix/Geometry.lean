import WidthSix.Affine
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Lin

structure Box where
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  x5 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  h : Nat
  deriving DecidableEq

structure Gaps where
  g0 : Nat
  g1 : Nat
  g2 : Nat
  g3 : Nat
  g4 : Nat
  g5 : Nat
  g6 : Nat
  g7 : Nat
  g8 : Nat
  g9 : Nat
  g10 : Nat

def Good (s : Box) :=
  s.x1 ≤ s.x2 ∧ s.x2 ≤ s.x3 ∧ s.x3 ≤ s.x4 ∧ s.x4 ≤ s.x5 ∧ s.p1 ≤ s.p2 ∧ s.p2 ≤ s.p3 ∧ s.p3 ≤ s.p4 ∧ s.p4 ≤ s.p5 ∧ s.p5 ≤ s.h ∧ s.x1 < s.p1 ∧ s.x2 < s.p2 ∧ s.x3 < s.p3 ∧ s.x4 < s.p4 ∧ s.x5 < s.p5
def skip (s : Box) := ((s.p1-(s.x1+1))+((s.p2-(s.x2+1))+((s.p3-(s.x3+1))+((s.p4-(s.x4+1))+(s.p5-(s.x5+1))))))
def mingarc (s : Box) :=
  (if s.x5 < s.p1 then (s.h-s.p1+0+0) else (if s.x4 < s.p1 then (s.h-s.p1+1+(s.h-s.p5+0+0)) else (if s.x3 < s.p1 then (s.h-s.p1+2+(if s.x5 < s.p4 then (s.h-s.p4+0+0) else (s.h-s.p4+1+(s.h-s.p5+0+0)))) else (if s.x2 < s.p1 then (s.h-s.p1+3+(if s.x5 < s.p3 then (s.h-s.p3+0+0) else (if s.x4 < s.p3 then (s.h-s.p3+1+(s.h-s.p5+0+0)) else (s.h-s.p3+2+(if s.x5 < s.p4 then (s.h-s.p4+0+0) else (s.h-s.p4+1+(s.h-s.p5+0+0))))))) else (s.h-s.p1+4+(if s.x5 < s.p2 then (s.h-s.p2+0+0) else (if s.x4 < s.p2 then (s.h-s.p2+1+(s.h-s.p5+0+0)) else (if s.x3 < s.p2 then (s.h-s.p2+2+(if s.x5 < s.p4 then (s.h-s.p4+0+0) else (s.h-s.p4+1+(s.h-s.p5+0+0)))) else (s.h-s.p2+3+(if s.x5 < s.p3 then (s.h-s.p3+0+0) else (if s.x4 < s.p3 then (s.h-s.p3+1+(s.h-s.p5+0+0)) else (s.h-s.p3+2+(if s.x5 < s.p4 then (s.h-s.p4+0+0) else (s.h-s.p4+1+(s.h-s.p5+0+0)))))))))))))))

def Valid6 (n : Nat) (s : Box) := Good s ∧ s.h+5 = n
def area (s : Box) := s.h + 5 + skip s
def bounce (s : Box) := s.h + 5 + mingarc s

theorem boxEq {u v : Box}
    (ex1 : u.x1 = v.x1)
    (ex2 : u.x2 = v.x2)
    (ex3 : u.x3 = v.x3)
    (ex4 : u.x4 = v.x4)
    (ex5 : u.x5 = v.x5)
    (ep1 : u.p1 = v.p1)
    (ep2 : u.p2 = v.p2)
    (ep3 : u.p3 = v.p3)
    (ep4 : u.p4 = v.p4)
    (ep5 : u.p5 = v.p5)
    (eh : u.h = v.h)
    : u = v := by
  cases u; cases v; dsimp only at *
  cases ex1; cases ex2; cases ex3; cases ex4; cases ex5; cases ep1; cases ep2; cases ep3; cases ep4; cases ep5; cases eh; rfl

def pos0 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let x4 := x3+g.g3
  let x5 := x4+g.g4
  let p1 := x5+1+g.g5
  let p2 := p1+g.g6
  let p3 := p2+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff0 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.x4-(s.x3),s.x5-(s.x4),s.p1-(s.x5+1),s.p2-(s.p1),s.p3-(s.p2),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case0 (g : Gaps) := point row0 [g.g0,g.g10,0,0,0,0,g.g1,g.g9,0,0,0,0,0,0,0,g.g2,g.g8,0,0,0,0,0,g.g3,g.g7,0,0,g.g4,g.g6,g.g5]
def read0 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 26,readV v 28,readV v 27,readV v 23,readV v 16,readV v 7,readV v 1⟩
def image0 (v : Vec) := pos0 (read0 v)

def pos1 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let x4 := x3+g.g3
  let p1 := x4+1+g.g4
  let x5 := p1+g.g5
  let p2 := x5+1+g.g6
  let p3 := p2+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff1 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.x4-(s.x3),s.p1-(s.x4+1),s.x5-(s.p1),s.p2-(s.x5+1),s.p3-(s.p2),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case1 (g : Gaps) := point row1 [g.g0,0,g.g10,0,0,0,g.g1,g.g9,0,0,0,0,0,0,0,g.g2,g.g8,0,0,0,0,0,g.g3,g.g5,g.g7,0,g.g4,g.g6,0]
def read1 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 26,readV v 23,readV v 27,readV v 24,readV v 16,readV v 7,readV v 2⟩
def image1 (v : Vec) := pos1 (read1 v)

def pos2 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let x4 := x3+g.g3
  let p1 := x4+1+g.g4
  let p2 := p1+g.g5
  let x5 := p2+g.g6
  let p3 := x5+1+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff2 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.x4-(s.x3),s.p1-(s.x4+1),s.p2-(s.p1),s.x5-(s.p2),s.p3-(s.x5+1),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case2 (g : Gaps) := point row2 [g.g0,0,g.g10,0,0,0,g.g1,g.g9,0,0,0,0,0,0,0,g.g2,g.g6,g.g8,0,0,0,0,g.g3,g.g5,g.g7,0,g.g4,0,0]
def read2 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 26,readV v 23,readV v 16,readV v 24,readV v 17,readV v 7,readV v 2⟩
def image2 (v : Vec) := pos2 (read2 v)

def pos3 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let x4 := x3+g.g3
  let p1 := x4+1+g.g4
  let p2 := p1+g.g5
  let p3 := p2+g.g6
  let x5 := p3+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff3 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.x4-(s.x3),s.p1-(s.x4+1),s.p2-(s.p1),s.p3-(s.p2),s.x5-(s.p3),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case3 (g : Gaps) := point row3 [g.g0,0,g.g10,0,0,0,g.g1,g.g7,g.g9,0,0,0,0,0,0,g.g2,g.g6,g.g8,0,0,0,0,g.g3,g.g5,0,0,g.g4,0,0]
def read3 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 26,readV v 23,readV v 16,readV v 7,readV v 17,readV v 8,readV v 2⟩
def image3 (v : Vec) := pos3 (read3 v)

def pos4 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let x4 := x3+g.g3
  let p1 := x4+1+g.g4
  let p2 := p1+g.g5
  let p3 := p2+g.g6
  let p4 := p3+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff4 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.x4-(s.x3),s.p1-(s.x4+1),s.p2-(s.p1),s.p3-(s.p2),s.p4-(s.p3),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case4 (g : Gaps) := point row4 [g.g0,g.g8,g.g10,0,0,0,g.g1,g.g7,g.g9,0,0,0,0,0,0,g.g2,g.g6,0,0,0,0,0,g.g3,g.g5,0,0,g.g4,0,0]
def read4 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 26,readV v 23,readV v 16,readV v 7,readV v 1,readV v 8,readV v 2⟩
def image4 (v : Vec) := pos4 (read4 v)

def pos5 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let p1 := x3+1+g.g3
  let x4 := p1+g.g4
  let x5 := x4+g.g5
  let p2 := x5+1+g.g6
  let p3 := p2+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff5 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.p1-(s.x3+1),s.x4-(s.p1),s.x5-(s.x4),s.p2-(s.x5+1),s.p3-(s.p2),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case5 (g : Gaps) := point row5 [g.g0,0,g.g10,0,0,0,g.g1,0,0,g.g9,0,0,0,0,0,g.g2,g.g4,g.g8,0,0,0,0,g.g3,g.g5,g.g7,0,0,g.g6,0]
def read5 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 16,readV v 23,readV v 27,readV v 24,readV v 17,readV v 9,readV v 2⟩
def image5 (v : Vec) := pos5 (read5 v)

def pos6 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let p1 := x3+1+g.g3
  let x4 := p1+g.g4
  let p2 := x4+1+g.g5
  let x5 := p2+g.g6
  let p3 := x5+1+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff6 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.p1-(s.x3+1),s.x4-(s.p1),s.p2-(s.x4+1),s.x5-(s.p2),s.p3-(s.x5+1),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case6 (g : Gaps) := point row6 [g.g0,0,g.g10,0,0,0,g.g1,0,0,g.g9,0,0,0,0,0,g.g2,g.g4,g.g6,g.g8,0,0,0,g.g3,g.g5,g.g7,0,0,0,0]
def read6 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 16,readV v 23,readV v 17,readV v 24,readV v 18,readV v 9,readV v 2⟩
def image6 (v : Vec) := pos6 (read6 v)

def pos7 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let p1 := x3+1+g.g3
  let x4 := p1+g.g4
  let p2 := x4+1+g.g5
  let p3 := p2+g.g6
  let x5 := p3+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff7 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.p1-(s.x3+1),s.x4-(s.p1),s.p2-(s.x4+1),s.p3-(s.p2),s.x5-(s.p3),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case7 (g : Gaps) := point row7 [g.g0,0,g.g10,0,0,0,g.g1,g.g7,0,g.g9,0,0,0,0,0,g.g2,g.g4,g.g6,g.g8,0,0,0,g.g3,g.g5,0,0,0,0,0]
def read7 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 16,readV v 23,readV v 17,readV v 7,readV v 18,readV v 9,readV v 2⟩
def image7 (v : Vec) := pos7 (read7 v)

def pos8 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let p1 := x3+1+g.g3
  let x4 := p1+g.g4
  let p2 := x4+1+g.g5
  let p3 := p2+g.g6
  let p4 := p3+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff8 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.p1-(s.x3+1),s.x4-(s.p1),s.p2-(s.x4+1),s.p3-(s.p2),s.p4-(s.p3),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case8 (g : Gaps) := point row8 [g.g0,0,g.g8,g.g10,0,0,g.g1,g.g7,0,g.g9,0,0,0,0,0,g.g2,g.g4,g.g6,0,0,0,0,g.g3,g.g5,0,0,0,0,0]
def read8 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 16,readV v 23,readV v 17,readV v 7,readV v 2,readV v 9,readV v 3⟩
def image8 (v : Vec) := pos8 (read8 v)

def pos9 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let p1 := x3+1+g.g3
  let p2 := p1+g.g4
  let x4 := p2+g.g5
  let x5 := x4+g.g6
  let p3 := x5+1+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff9 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.p1-(s.x3+1),s.p2-(s.p1),s.x4-(s.p2),s.x5-(s.x4),s.p3-(s.x5+1),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case9 (g : Gaps) := point row9 [g.g0,0,g.g10,0,0,0,g.g1,g.g5,0,g.g9,0,0,0,0,0,g.g2,g.g4,g.g6,g.g8,0,0,0,g.g3,g.g7,0,0,0,0,0]
def read9 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 16,readV v 7,readV v 17,readV v 23,readV v 18,readV v 9,readV v 2⟩
def image9 (v : Vec) := pos9 (read9 v)

def pos10 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let p1 := x3+1+g.g3
  let p2 := p1+g.g4
  let x4 := p2+g.g5
  let p3 := x4+1+g.g6
  let x5 := p3+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff10 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.p1-(s.x3+1),s.p2-(s.p1),s.x4-(s.p2),s.p3-(s.x4+1),s.x5-(s.p3),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case10 (g : Gaps) := point row10 [g.g0,0,g.g10,0,0,0,g.g1,g.g5,g.g7,g.g9,0,0,0,0,0,g.g2,g.g4,g.g6,g.g8,0,0,0,g.g3,0,0,0,0,0,0]
def read10 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 16,readV v 7,readV v 17,readV v 8,readV v 18,readV v 9,readV v 2⟩
def image10 (v : Vec) := pos10 (read10 v)

def pos11 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let p1 := x3+1+g.g3
  let p2 := p1+g.g4
  let x4 := p2+g.g5
  let p3 := x4+1+g.g6
  let p4 := p3+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff11 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.p1-(s.x3+1),s.p2-(s.p1),s.x4-(s.p2),s.p3-(s.x4+1),s.p4-(s.p3),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case11 (g : Gaps) := point row11 [g.g0,0,g.g8,g.g10,0,0,g.g1,g.g5,g.g7,g.g9,0,0,0,0,0,g.g2,g.g4,g.g6,0,0,0,0,g.g3,0,0,0,0,0,0]
def read11 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 16,readV v 7,readV v 17,readV v 8,readV v 2,readV v 9,readV v 3⟩
def image11 (v : Vec) := pos11 (read11 v)

def pos12 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let p1 := x3+1+g.g3
  let p2 := p1+g.g4
  let p3 := p2+g.g5
  let x4 := p3+g.g6
  let x5 := x4+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff12 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.p1-(s.x3+1),s.p2-(s.p1),s.p3-(s.p2),s.x4-(s.p3),s.x5-(s.x4),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case12 (g : Gaps) := point row12 [g.g0,g.g6,g.g10,0,0,0,g.g1,g.g5,g.g7,g.g9,0,0,0,0,0,g.g2,g.g4,g.g8,0,0,0,0,g.g3,0,0,0,0,0,0]
def read12 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 16,readV v 7,readV v 1,readV v 8,readV v 17,readV v 9,readV v 2⟩
def image12 (v : Vec) := pos12 (read12 v)

def pos13 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let x3 := x2+g.g2
  let p1 := x3+1+g.g3
  let p2 := p1+g.g4
  let p3 := p2+g.g5
  let x4 := p3+g.g6
  let p4 := x4+1+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff13 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.x3-(s.x2),s.p1-(s.x3+1),s.p2-(s.p1),s.p3-(s.p2),s.x4-(s.p3),s.p4-(s.x4+1),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case13 (g : Gaps) := point row13 [g.g0,g.g6,g.g8,g.g10,0,0,g.g1,g.g5,g.g7,g.g9,0,0,0,0,0,g.g2,g.g4,0,0,0,0,0,g.g3,0,0,0,0,0,0]
def read13 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 22,readV v 16,readV v 7,readV v 1,readV v 8,readV v 2,readV v 9,readV v 3⟩
def image13 (v : Vec) := pos13 (read13 v)

def pos14 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let x3 := p1+g.g3
  let x4 := x3+g.g4
  let x5 := x4+g.g5
  let p2 := x5+1+g.g6
  let p3 := p2+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff14 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.x3-(s.p1),s.x4-(s.x3),s.x5-(s.x4),s.p2-(s.x5+1),s.p3-(s.p2),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case14 (g : Gaps) := point row14 [g.g0,0,g.g10,0,0,0,g.g1,g.g3,0,g.g9,0,0,0,0,0,g.g2,g.g4,0,0,g.g8,0,0,0,g.g5,g.g7,0,0,g.g6,0]
def read14 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 16,readV v 23,readV v 27,readV v 24,readV v 19,readV v 9,readV v 2⟩
def image14 (v : Vec) := pos14 (read14 v)

def pos15 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let x3 := p1+g.g3
  let x4 := x3+g.g4
  let p2 := x4+1+g.g5
  let x5 := p2+g.g6
  let p3 := x5+1+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff15 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.x3-(s.p1),s.x4-(s.x3),s.p2-(s.x4+1),s.x5-(s.p2),s.p3-(s.x5+1),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case15 (g : Gaps) := point row15 [g.g0,0,g.g10,0,0,0,g.g1,g.g3,0,g.g9,0,0,0,0,0,g.g2,g.g4,g.g6,0,g.g8,0,0,0,g.g5,g.g7,0,0,0,0]
def read15 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 16,readV v 23,readV v 17,readV v 24,readV v 19,readV v 9,readV v 2⟩
def image15 (v : Vec) := pos15 (read15 v)

def pos16 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let x3 := p1+g.g3
  let x4 := x3+g.g4
  let p2 := x4+1+g.g5
  let p3 := p2+g.g6
  let x5 := p3+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff16 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.x3-(s.p1),s.x4-(s.x3),s.p2-(s.x4+1),s.p3-(s.p2),s.x5-(s.p3),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case16 (g : Gaps) := point row16 [g.g0,0,0,g.g10,0,0,g.g1,g.g3,0,g.g7,g.g9,0,0,0,0,g.g2,g.g4,g.g6,0,g.g8,0,0,0,g.g5,0,0,0,0,0]
def read16 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 16,readV v 23,readV v 17,readV v 9,readV v 19,readV v 10,readV v 3⟩
def image16 (v : Vec) := pos16 (read16 v)

def pos17 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let x3 := p1+g.g3
  let x4 := x3+g.g4
  let p2 := x4+1+g.g5
  let p3 := p2+g.g6
  let p4 := p3+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff17 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.x3-(s.p1),s.x4-(s.x3),s.p2-(s.x4+1),s.p3-(s.p2),s.p4-(s.p3),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case17 (g : Gaps) := point row17 [g.g0,0,g.g8,g.g10,0,0,g.g1,g.g3,0,g.g7,g.g9,0,0,0,0,g.g2,g.g4,g.g6,0,0,0,0,0,g.g5,0,0,0,0,0]
def read17 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 16,readV v 23,readV v 17,readV v 9,readV v 2,readV v 10,readV v 3⟩
def image17 (v : Vec) := pos17 (read17 v)

def pos18 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let x3 := p1+g.g3
  let p2 := x3+1+g.g4
  let x4 := p2+g.g5
  let x5 := x4+g.g6
  let p3 := x5+1+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff18 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.x3-(s.p1),s.p2-(s.x3+1),s.x4-(s.p2),s.x5-(s.x4),s.p3-(s.x5+1),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case18 (g : Gaps) := point row18 [g.g0,0,g.g10,0,0,0,g.g1,g.g3,g.g5,g.g9,0,0,0,0,0,g.g2,g.g4,g.g6,0,g.g8,0,0,0,g.g7,0,0,0,0,0]
def read18 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 16,readV v 8,readV v 17,readV v 23,readV v 19,readV v 9,readV v 2⟩
def image18 (v : Vec) := pos18 (read18 v)

def pos19 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let x3 := p1+g.g3
  let p2 := x3+1+g.g4
  let x4 := p2+g.g5
  let p3 := x4+1+g.g6
  let x5 := p3+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff19 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.x3-(s.p1),s.p2-(s.x3+1),s.x4-(s.p2),s.p3-(s.x4+1),s.x5-(s.p3),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case19 (g : Gaps) := point row19 [g.g0,0,0,g.g10,0,0,g.g1,g.g3,g.g5,g.g7,g.g9,0,0,0,0,g.g2,g.g4,g.g6,0,g.g8,0,0,0,0,0,0,0,0,0]
def read19 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 16,readV v 8,readV v 17,readV v 9,readV v 19,readV v 10,readV v 3⟩
def image19 (v : Vec) := pos19 (read19 v)

def pos20 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let x3 := p1+g.g3
  let p2 := x3+1+g.g4
  let x4 := p2+g.g5
  let p3 := x4+1+g.g6
  let p4 := p3+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff20 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.x3-(s.p1),s.p2-(s.x3+1),s.x4-(s.p2),s.p3-(s.x4+1),s.p4-(s.p3),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case20 (g : Gaps) := point row20 [g.g0,0,g.g8,g.g10,0,0,g.g1,g.g3,g.g5,g.g7,g.g9,0,0,0,0,g.g2,g.g4,g.g6,0,0,0,0,0,0,0,0,0,0,0]
def read20 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 16,readV v 8,readV v 17,readV v 9,readV v 2,readV v 10,readV v 3⟩
def image20 (v : Vec) := pos20 (read20 v)

def pos21 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let x3 := p1+g.g3
  let p2 := x3+1+g.g4
  let p3 := p2+g.g5
  let x4 := p3+g.g6
  let x5 := x4+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff21 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.x3-(s.p1),s.p2-(s.x3+1),s.p3-(s.p2),s.x4-(s.p3),s.x5-(s.x4),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case21 (g : Gaps) := point row21 [g.g0,0,g.g6,g.g10,0,0,g.g1,g.g3,g.g5,g.g7,0,0,g.g9,0,0,g.g2,g.g4,0,0,g.g8,0,0,0,0,0,0,0,0,0]
def read21 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 16,readV v 8,readV v 2,readV v 9,readV v 19,readV v 12,readV v 3⟩
def image21 (v : Vec) := pos21 (read21 v)

def pos22 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let x3 := p1+g.g3
  let p2 := x3+1+g.g4
  let p3 := p2+g.g5
  let x4 := p3+g.g6
  let p4 := x4+1+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff22 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.x3-(s.p1),s.p2-(s.x3+1),s.p3-(s.p2),s.x4-(s.p3),s.p4-(s.x4+1),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case22 (g : Gaps) := point row22 [g.g0,0,g.g6,g.g8,g.g10,0,g.g1,g.g3,g.g5,g.g7,0,0,g.g9,0,0,g.g2,g.g4,0,0,0,0,0,0,0,0,0,0,0,0]
def read22 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 16,readV v 8,readV v 2,readV v 9,readV v 3,readV v 12,readV v 4⟩
def image22 (v : Vec) := pos22 (read22 v)

def pos23 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let p2 := p1+g.g3
  let x3 := p2+g.g4
  let x4 := x3+g.g5
  let x5 := x4+g.g6
  let p3 := x5+1+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff23 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.p2-(s.p1),s.x3-(s.p2),s.x4-(s.x3),s.x5-(s.x4),s.p3-(s.x5+1),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case23 (g : Gaps) := point row23 [g.g0,g.g4,g.g10,0,0,0,g.g1,g.g3,g.g5,g.g9,0,0,0,0,0,g.g2,g.g6,0,0,g.g8,0,0,0,g.g7,0,0,0,0,0]
def read23 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 1,readV v 8,readV v 16,readV v 23,readV v 19,readV v 9,readV v 2⟩
def image23 (v : Vec) := pos23 (read23 v)

def pos24 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let p2 := p1+g.g3
  let x3 := p2+g.g4
  let x4 := x3+g.g5
  let p3 := x4+1+g.g6
  let x5 := p3+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff24 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.p2-(s.p1),s.x3-(s.p2),s.x4-(s.x3),s.p3-(s.x4+1),s.x5-(s.p3),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case24 (g : Gaps) := point row24 [g.g0,g.g4,0,g.g10,0,0,g.g1,g.g3,g.g5,g.g7,g.g9,0,0,0,0,g.g2,g.g6,0,0,g.g8,0,0,0,0,0,0,0,0,0]
def read24 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 1,readV v 8,readV v 16,readV v 9,readV v 19,readV v 10,readV v 3⟩
def image24 (v : Vec) := pos24 (read24 v)

def pos25 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let p2 := p1+g.g3
  let x3 := p2+g.g4
  let x4 := x3+g.g5
  let p3 := x4+1+g.g6
  let p4 := p3+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff25 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.p2-(s.p1),s.x3-(s.p2),s.x4-(s.x3),s.p3-(s.x4+1),s.p4-(s.p3),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case25 (g : Gaps) := point row25 [g.g0,g.g4,g.g8,g.g10,0,0,g.g1,g.g3,g.g5,g.g7,g.g9,0,0,0,0,g.g2,g.g6,0,0,0,0,0,0,0,0,0,0,0,0]
def read25 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 1,readV v 8,readV v 16,readV v 9,readV v 2,readV v 10,readV v 3⟩
def image25 (v : Vec) := pos25 (read25 v)

def pos26 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let p2 := p1+g.g3
  let x3 := p2+g.g4
  let p3 := x3+1+g.g5
  let x4 := p3+g.g6
  let x5 := x4+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff26 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.p2-(s.p1),s.x3-(s.p2),s.p3-(s.x3+1),s.x4-(s.p3),s.x5-(s.x4),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case26 (g : Gaps) := point row26 [g.g0,g.g4,g.g6,g.g10,0,0,g.g1,g.g3,g.g5,g.g7,0,0,g.g9,0,0,g.g2,0,0,0,g.g8,0,0,0,0,0,0,0,0,0]
def read26 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 1,readV v 8,readV v 2,readV v 9,readV v 19,readV v 12,readV v 3⟩
def image26 (v : Vec) := pos26 (read26 v)

def pos27 (g : Gaps) : Box :=
  let x1 := g.g0
  let x2 := x1+g.g1
  let p1 := x2+1+g.g2
  let p2 := p1+g.g3
  let x3 := p2+g.g4
  let p3 := x3+1+g.g5
  let x4 := p3+g.g6
  let p4 := x4+1+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff27 (s : Box) : Gaps := ⟨s.x1,s.x2-(s.x1),s.p1-(s.x2+1),s.p2-(s.p1),s.x3-(s.p2),s.p3-(s.x3+1),s.x4-(s.p3),s.p4-(s.x4+1),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case27 (g : Gaps) := point row27 [g.g0,g.g4,g.g6,g.g8,g.g10,0,g.g1,g.g3,g.g5,g.g7,0,0,g.g9,0,0,g.g2,0,0,0,0,0,0,0,0,0,0,0,0,0]
def read27 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 15,readV v 7,readV v 1,readV v 8,readV v 2,readV v 9,readV v 3,readV v 12,readV v 4⟩
def image27 (v : Vec) := pos27 (read27 v)

def pos28 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let x3 := x2+g.g3
  let x4 := x3+g.g4
  let x5 := x4+g.g5
  let p2 := x5+1+g.g6
  let p3 := p2+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff28 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.x3-(s.x2),s.x4-(s.x3),s.x5-(s.x4),s.p2-(s.x5+1),s.p3-(s.p2),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case28 (g : Gaps) := point row28 [g.g0,g.g2,g.g10,0,0,0,g.g1,g.g3,0,g.g9,0,0,0,0,0,0,g.g4,0,0,g.g8,0,0,0,g.g5,0,g.g7,0,g.g6,0]
def read28 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 16,readV v 23,readV v 27,readV v 25,readV v 19,readV v 9,readV v 2⟩
def image28 (v : Vec) := pos28 (read28 v)

def pos29 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let x3 := x2+g.g3
  let x4 := x3+g.g4
  let p2 := x4+1+g.g5
  let x5 := p2+g.g6
  let p3 := x5+1+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff29 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.x3-(s.x2),s.x4-(s.x3),s.p2-(s.x4+1),s.x5-(s.p2),s.p3-(s.x5+1),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case29 (g : Gaps) := point row29 [g.g0,g.g2,0,g.g10,0,0,g.g1,g.g3,0,g.g9,0,0,0,0,0,0,g.g4,0,0,g.g6,g.g8,0,0,g.g5,0,g.g7,0,0,0]
def read29 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 16,readV v 23,readV v 19,readV v 25,readV v 20,readV v 9,readV v 3⟩
def image29 (v : Vec) := pos29 (read29 v)

def pos30 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let x3 := x2+g.g3
  let x4 := x3+g.g4
  let p2 := x4+1+g.g5
  let p3 := p2+g.g6
  let x5 := p3+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff30 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.x3-(s.x2),s.x4-(s.x3),s.p2-(s.x4+1),s.p3-(s.p2),s.x5-(s.p3),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case30 (g : Gaps) := point row30 [g.g0,g.g2,0,g.g10,0,0,g.g1,g.g3,0,g.g7,g.g9,0,0,0,0,0,g.g4,0,0,g.g6,g.g8,0,0,g.g5,0,0,0,0,0]
def read30 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 16,readV v 23,readV v 19,readV v 9,readV v 20,readV v 10,readV v 3⟩
def image30 (v : Vec) := pos30 (read30 v)

def pos31 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let x3 := x2+g.g3
  let x4 := x3+g.g4
  let p2 := x4+1+g.g5
  let p3 := p2+g.g6
  let p4 := p3+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff31 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.x3-(s.x2),s.x4-(s.x3),s.p2-(s.x4+1),s.p3-(s.p2),s.p4-(s.p3),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case31 (g : Gaps) := point row31 [g.g0,g.g2,g.g8,g.g10,0,0,g.g1,g.g3,0,g.g7,g.g9,0,0,0,0,0,g.g4,0,0,g.g6,0,0,0,g.g5,0,0,0,0,0]
def read31 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 16,readV v 23,readV v 19,readV v 9,readV v 2,readV v 10,readV v 3⟩
def image31 (v : Vec) := pos31 (read31 v)

def pos32 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let x3 := x2+g.g3
  let p2 := x3+1+g.g4
  let x4 := p2+g.g5
  let x5 := x4+g.g6
  let p3 := x5+1+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff32 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.x3-(s.x2),s.p2-(s.x3+1),s.x4-(s.p2),s.x5-(s.x4),s.p3-(s.x5+1),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case32 (g : Gaps) := point row32 [g.g0,g.g2,0,g.g10,0,0,g.g1,g.g3,0,g.g5,0,0,g.g9,0,0,0,g.g4,0,0,g.g6,g.g8,0,0,0,0,g.g7,0,0,0]
def read32 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 16,readV v 9,readV v 19,readV v 25,readV v 20,readV v 12,readV v 3⟩
def image32 (v : Vec) := pos32 (read32 v)

def pos33 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let x3 := x2+g.g3
  let p2 := x3+1+g.g4
  let x4 := p2+g.g5
  let p3 := x4+1+g.g6
  let x5 := p3+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff33 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.x3-(s.x2),s.p2-(s.x3+1),s.x4-(s.p2),s.p3-(s.x4+1),s.x5-(s.p3),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case33 (g : Gaps) := point row33 [g.g0,g.g2,0,g.g10,0,0,g.g1,g.g3,0,g.g5,g.g7,0,g.g9,0,0,0,g.g4,0,0,g.g6,g.g8,0,0,0,0,0,0,0,0]
def read33 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 16,readV v 9,readV v 19,readV v 10,readV v 20,readV v 12,readV v 3⟩
def image33 (v : Vec) := pos33 (read33 v)

def pos34 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let x3 := x2+g.g3
  let p2 := x3+1+g.g4
  let x4 := p2+g.g5
  let p3 := x4+1+g.g6
  let p4 := p3+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff34 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.x3-(s.x2),s.p2-(s.x3+1),s.x4-(s.p2),s.p3-(s.x4+1),s.p4-(s.p3),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case34 (g : Gaps) := point row34 [g.g0,g.g2,0,g.g8,g.g10,0,g.g1,g.g3,0,g.g5,g.g7,0,g.g9,0,0,0,g.g4,0,0,g.g6,0,0,0,0,0,0,0,0,0]
def read34 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 16,readV v 9,readV v 19,readV v 10,readV v 3,readV v 12,readV v 4⟩
def image34 (v : Vec) := pos34 (read34 v)

def pos35 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let x3 := x2+g.g3
  let p2 := x3+1+g.g4
  let p3 := p2+g.g5
  let x4 := p3+g.g6
  let x5 := x4+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff35 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.x3-(s.x2),s.p2-(s.x3+1),s.p3-(s.p2),s.x4-(s.p3),s.x5-(s.x4),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case35 (g : Gaps) := point row35 [g.g0,g.g2,g.g6,g.g10,0,0,g.g1,g.g3,0,g.g5,g.g7,0,g.g9,0,0,0,g.g4,0,0,g.g8,0,0,0,0,0,0,0,0,0]
def read35 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 16,readV v 9,readV v 2,readV v 10,readV v 19,readV v 12,readV v 3⟩
def image35 (v : Vec) := pos35 (read35 v)

def pos36 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let x3 := x2+g.g3
  let p2 := x3+1+g.g4
  let p3 := p2+g.g5
  let x4 := p3+g.g6
  let p4 := x4+1+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff36 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.x3-(s.x2),s.p2-(s.x3+1),s.p3-(s.p2),s.x4-(s.p3),s.p4-(s.x4+1),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case36 (g : Gaps) := point row36 [g.g0,g.g2,g.g6,g.g8,g.g10,0,g.g1,g.g3,0,g.g5,g.g7,0,g.g9,0,0,0,g.g4,0,0,0,0,0,0,0,0,0,0,0,0]
def read36 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 16,readV v 9,readV v 2,readV v 10,readV v 3,readV v 12,readV v 4⟩
def image36 (v : Vec) := pos36 (read36 v)

def pos37 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let p2 := x2+1+g.g3
  let x3 := p2+g.g4
  let x4 := x3+g.g5
  let x5 := x4+g.g6
  let p3 := x5+1+g.g7
  let p4 := p3+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff37 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.p2-(s.x2+1),s.x3-(s.p2),s.x4-(s.x3),s.x5-(s.x4),s.p3-(s.x5+1),s.p4-(s.p3),s.p5-(s.p4),s.h-(s.p5)⟩
def case37 (g : Gaps) := point row37 [g.g0,g.g2,g.g4,g.g10,0,0,g.g1,g.g3,0,g.g5,0,0,g.g9,0,0,0,0,0,0,g.g6,0,g.g8,0,0,0,g.g7,0,0,0]
def read37 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 2,readV v 9,readV v 19,readV v 25,readV v 21,readV v 12,readV v 3⟩
def image37 (v : Vec) := pos37 (read37 v)

def pos38 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let p2 := x2+1+g.g3
  let x3 := p2+g.g4
  let x4 := x3+g.g5
  let p3 := x4+1+g.g6
  let x5 := p3+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff38 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.p2-(s.x2+1),s.x3-(s.p2),s.x4-(s.x3),s.p3-(s.x4+1),s.x5-(s.p3),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case38 (g : Gaps) := point row38 [g.g0,g.g2,g.g4,0,g.g10,0,g.g1,g.g3,0,g.g5,0,0,g.g7,g.g9,0,0,0,0,0,g.g6,0,g.g8,0,0,0,0,0,0,0]
def read38 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 2,readV v 9,readV v 19,readV v 12,readV v 21,readV v 13,readV v 4⟩
def image38 (v : Vec) := pos38 (read38 v)

def pos39 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let p2 := x2+1+g.g3
  let x3 := p2+g.g4
  let x4 := x3+g.g5
  let p3 := x4+1+g.g6
  let p4 := p3+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff39 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.p2-(s.x2+1),s.x3-(s.p2),s.x4-(s.x3),s.p3-(s.x4+1),s.p4-(s.p3),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case39 (g : Gaps) := point row39 [g.g0,g.g2,g.g4,g.g8,g.g10,0,g.g1,g.g3,0,g.g5,0,0,g.g7,g.g9,0,0,0,0,0,g.g6,0,0,0,0,0,0,0,0,0]
def read39 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 2,readV v 9,readV v 19,readV v 12,readV v 3,readV v 13,readV v 4⟩
def image39 (v : Vec) := pos39 (read39 v)

def pos40 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let p2 := x2+1+g.g3
  let x3 := p2+g.g4
  let p3 := x3+1+g.g5
  let x4 := p3+g.g6
  let x5 := x4+g.g7
  let p4 := x5+1+g.g8
  let p5 := p4+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff40 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.p2-(s.x2+1),s.x3-(s.p2),s.p3-(s.x3+1),s.x4-(s.p3),s.x5-(s.x4),s.p4-(s.x5+1),s.p5-(s.p4),s.h-(s.p5)⟩
def case40 (g : Gaps) := point row40 [g.g0,g.g2,g.g4,g.g6,g.g10,0,g.g1,g.g3,0,g.g5,0,0,g.g7,0,g.g9,0,0,0,0,0,0,g.g8,0,0,0,0,0,0,0]
def read40 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 2,readV v 9,readV v 3,readV v 12,readV v 21,readV v 14,readV v 4⟩
def image40 (v : Vec) := pos40 (read40 v)

def pos41 (g : Gaps) : Box :=
  let x1 := g.g0
  let p1 := x1+1+g.g1
  let x2 := p1+g.g2
  let p2 := x2+1+g.g3
  let x3 := p2+g.g4
  let p3 := x3+1+g.g5
  let x4 := p3+g.g6
  let p4 := x4+1+g.g7
  let x5 := p4+g.g8
  let p5 := x5+1+g.g9
  let h := p5+g.g10
  ⟨x1,x2,x3,x4,x5,p1,p2,p3,p4,p5,h⟩
def diff41 (s : Box) : Gaps := ⟨s.x1,s.p1-(s.x1+1),s.x2-(s.p1),s.p2-(s.x2+1),s.x3-(s.p2),s.p3-(s.x3+1),s.x4-(s.p3),s.p4-(s.x4+1),s.x5-(s.p4),s.p5-(s.x5+1),s.h-(s.p5)⟩
def case41 (g : Gaps) := point row41 [g.g0,g.g2,g.g4,g.g6,g.g8,g.g10,g.g1,g.g3,0,g.g5,0,0,g.g7,0,g.g9,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def read41 (v : Vec) : Gaps := ⟨readV v 0,readV v 6,readV v 1,readV v 7,readV v 2,readV v 9,readV v 3,readV v 12,readV v 4,readV v 14,readV v 5⟩
def image41 (v : Vec) := pos41 (read41 v)

def encode (s : Box) : State :=
  (if s.x2 < s.p1 then (if s.x3 < s.p1 then (if s.x4 < s.p1 then (if s.x5 < s.p1 then case0 (diff0 s) else (if s.x5 < s.p2 then case1 (diff1 s) else (if s.x5 < s.p3 then case2 (diff2 s) else (if s.x5 < s.p4 then case3 (diff3 s) else case4 (diff4 s))))) else (if s.x4 < s.p2 then (if s.x5 < s.p2 then case5 (diff5 s) else (if s.x5 < s.p3 then case6 (diff6 s) else (if s.x5 < s.p4 then case7 (diff7 s) else case8 (diff8 s)))) else (if s.x4 < s.p3 then (if s.x5 < s.p3 then case9 (diff9 s) else (if s.x5 < s.p4 then case10 (diff10 s) else case11 (diff11 s))) else (if s.x5 < s.p4 then case12 (diff12 s) else case13 (diff13 s))))) else (if s.x3 < s.p2 then (if s.x4 < s.p2 then (if s.x5 < s.p2 then case14 (diff14 s) else (if s.x5 < s.p3 then case15 (diff15 s) else (if s.x5 < s.p4 then case16 (diff16 s) else case17 (diff17 s)))) else (if s.x4 < s.p3 then (if s.x5 < s.p3 then case18 (diff18 s) else (if s.x5 < s.p4 then case19 (diff19 s) else case20 (diff20 s))) else (if s.x5 < s.p4 then case21 (diff21 s) else case22 (diff22 s)))) else (if s.x4 < s.p3 then (if s.x5 < s.p3 then case23 (diff23 s) else (if s.x5 < s.p4 then case24 (diff24 s) else case25 (diff25 s))) else (if s.x5 < s.p4 then case26 (diff26 s) else case27 (diff27 s))))) else (if s.x3 < s.p2 then (if s.x4 < s.p2 then (if s.x5 < s.p2 then case28 (diff28 s) else (if s.x5 < s.p3 then case29 (diff29 s) else (if s.x5 < s.p4 then case30 (diff30 s) else case31 (diff31 s)))) else (if s.x4 < s.p3 then (if s.x5 < s.p3 then case32 (diff32 s) else (if s.x5 < s.p4 then case33 (diff33 s) else case34 (diff34 s))) else (if s.x5 < s.p4 then case35 (diff35 s) else case36 (diff36 s)))) else (if s.x4 < s.p3 then (if s.x5 < s.p3 then case37 (diff37 s) else (if s.x5 < s.p4 then case38 (diff38 s) else case39 (diff39 s))) else (if s.x5 < s.p4 then case40 (diff40 s) else case41 (diff41 s)))))
def decode (z : State) : Box :=
  pick image0 [image0,image1,image2,image3,image4,image5,image6,image7,image8,image9,image10,image11,image12,image13,image14,image15,image16,image17,image18,image19,image20,image21,image22,image23,image24,image25,image26,image27,image28,image29,image30,image31,image32,image33,image34,image35,image36,image37,image38,image39,image40,image41] (rank z.x.r rows) z.v

def Rel (s : Box) (z : State) :=
  Good s ∧ OK z ∧ rest z = true ∧ encode s = z ∧ decode z = s ∧
  s.h = (score z).d+1 ∧ skip s = (score z).a ∧ mingarc s = (score z).b

def Front (s : Box) := Rel s (encode s)
def Back (r : Row) := ∀ v, Full v → quiet v r.extra = true →
  Rel (decode (point r v)) (point r v)

theorem frontOf {s : Box} {z : State} (h : Rel s z) : Front s := by
  unfold Front; rw [h.2.2.2.1]; exact h
theorem backOf {s : Box} {z : State} (h : Rel s z) : Rel (decode z) z := by
  rw [h.2.2.2.2.1]; exact h

#print axioms encode
#print axioms decode
#print axioms frontOf

end WidthSix
