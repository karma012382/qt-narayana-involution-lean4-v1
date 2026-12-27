import WidthFour.Bounds

namespace WidthFour
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

attribute [local instance] goodDec clearDec partDec

def sampleBoxes (h : Nat) (fn : Box → Nat) : Nat :=
  through h fun r => through r fun q => through q fun p =>
  through (h-1) fun z => through z fun y => through y fun x =>
    let s : Box := ⟨x,y,z,p,q,r,h⟩
    if Good s then fn s else 0

def sampleBags (k : Nat) (fn : Bag → Nat) : Nat :=
  through k fun f => let k := k-f
  through k fun d => let k := k-d
  through k fun v => let k := k-v
  through k fun u => let k := k-u
  through k fun w => let k := k-w
  through k fun e => let k := k-e
  through k fun c => let k := k-c
  through k fun b => let k := k-b
  through k fun a =>
    let l : Bag := ⟨k-a,a,b,c,e,w,u,v,d,f⟩
    if Clear l then fn l else 0

def boxTest (s : Box) : Nat :=
  let l := encode s
  let t := exchange s
  if Clear l ∧ mass l + 1 = s.h ∧ decode l = s ∧
      wtQ l = skip s ∧ wtT l = mingarc s ∧
      Good t ∧ t.h = s.h ∧ exchange t = s ∧
      skip t = mingarc s ∧ mingarc t = skip s then 1 else 10000

def bagTest (l : Bag) : Nat :=
  let s := decode l
  if Good s ∧ mass l + 1 = s.h ∧ encode s = l ∧
      reflect (reflect l) = l ∧ Clear (reflect l) then 1 else 10000

def sampleArcs (n : Nat) (fn : Arcs → Nat) : Nat :=
  through (n-4) fun z0 => through z0 fun y0 => through y0 fun x0 =>
  let x := x0+1
  let y := y0+2
  let z := z0+3
  through (n-(x+1)) fun i => through (n-(y+1)) fun j => through (n-(z+1)) fun k =>
    let s : Arcs := ⟨x,y,z,x+1+i,y+1+j,z+1+k⟩
    if Partition n s then fn s else 0

def arcTest (n : Nat) (s : Arcs) : Nat :=
  let l := phi n s
  let t := tau n s
  if Clear l ∧ mass l + 4 = n ∧ psi l = s ∧
      wtQ l = arcSkip s ∧ wtT l = arcMingarc n s ∧
      Partition n t ∧ tau n t = s ∧ arcSkip t = arcMingarc n s ∧
      arcMingarc n t = arcSkip s then 1 else 10000

def census (n : Nat) :=
  (sampleArcs n (arcTest n), sampleBoxes (n-3) boxTest, sampleBags (n-4) bagTest)

theorem n4 : census 4 = (1,1,1) := by decide +kernel
theorem n5 : census 5 = (10,10,10) := by decide +kernel
theorem n6 : census 6 = (50,50,50) := by decide +kernel
theorem n7 : census 7 = (175,175,175) := by decide +kernel
theorem n8 : census 8 = (490,490,490) := by decide +kernel
#print axioms n7
#print axioms n8
#print axioms n4
#print axioms n5
#print axioms n6
end WidthFour
