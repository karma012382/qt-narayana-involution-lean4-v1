import WidthFive.Count
namespace WidthFive
open WidthFour (through)
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536
attribute [local instance] goodDec clearDec

def sampleBoxes (h : Nat) (fn : Box → Nat) : Nat :=
  through h fun s => through s fun r => through r fun q => through q fun p =>
  through (h-1) fun v => through v fun z => through z fun y => through y fun x =>
    let a : Box := ⟨x,y,z,v,p,q,r,s,h⟩
    if Good a then fn a else 0

def sampleBags (n : Nat) (fn : Bag → Nat) : Nat :=
  through n fun g => let n := n-g
  through n fun f => let n := n-f
  through n fun d => let n := n-d
  through n fun u => let n := n-u
  through n fun e => let n := n-e
  through n fun c => let n := n-c
  through n fun z => let n := n-z
  through n fun C => let n := n-C
  through n fun B => let n := n-B
  through n fun b => let n := n-b
  through n fun A => let n := n-A
  through n fun x => let n := n-x
  through n fun w => let n := n-w
  through n fun a =>
    let y : Bag := ⟨n-a,a,w,x,A,b,B,C,z,c,e,u,d,f,g⟩
    if Clear y then fn y else 0

def checkBox (s : Box) : Nat :=
  let l := Ψ5 s
  let t := Φ5 s
  if Clear l ∧ mass l + 1 = s.h ∧ Ψ5_inv l = s ∧ wtQ l = skip s ∧ wtT l = mingarc s ∧
      Good t ∧ t.h = s.h ∧ Φ5 t = s ∧ skip t = mingarc s ∧ mingarc t = skip s
  then 1 else 10000

def checkBag (l : Bag) : Nat :=
  let s := Ψ5_inv l
  if Good s ∧ mass l + 1 = s.h ∧ Ψ5 s = l ∧ reflect (reflect l) = l ∧ Clear (reflect l)
  then 1 else 10000

def census (n : Nat) :=
  (sampleBoxes (n-4) checkBox, sampleBags (n-5) checkBag)

theorem n5 : census 5 = (1,1) := by decide +kernel
theorem n6 : census 6 = (15,15) := by decide +kernel
theorem n7 : census 7 = (105,105) := by decide +kernel
theorem n8 : census 8 = (490,490) := by decide +kernel
theorem n9 : census 9 = (1764,1764) := by decide +kernel
theorem n10 : census 10 = (5292,5292) := by decide +kernel

#print axioms n5
#print axioms n6
#print axioms n7
#print axioms n8
#print axioms n9
#print axioms n10
end WidthFive
