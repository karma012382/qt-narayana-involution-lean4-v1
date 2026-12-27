import WidthFour.Involution
namespace WidthFour
set_option linter.unusedSimpArgs false

def cells (s : Box) := s.p + (s.q-s.x) + (s.r-s.y) + (s.h-s.z)

def afterTurn (s : Box) (x y : Nat) := (s.h-y) + (4-x)

def turnSum (s : Box) :=
  afterTurn s 1 0 +
  (if s.p ≤ s.y then
     afterTurn s 2 s.p +
       (if s.q ≤ s.z then afterTurn s 3 s.q + afterTurn s 4 s.r else afterTurn s 4 s.q)
   else if s.p ≤ s.z then afterTurn s 3 s.p + afterTurn s 4 s.r
   else afterTurn s 4 s.p)

def Poly.area {n : Nat} (s : Poly n) := cells s.val - n
def Poly.bounce {n : Nat} (s : Poly n) := turnSum s.val - n

theorem cellsCount (s : Box) (h : Good s) : cells s = s.h+3+skip s := by
  obtain ⟨xy,yz,_,_,rh,xp,yq,zr⟩ := h
  have xq := Nat.le_trans xy (Nat.le_of_lt yq)
  have yr := Nat.le_trans yz (Nat.le_of_lt zr)
  have zh := Nat.le_trans (Nat.le_of_lt zr) rh
  have span := spanSum _ _ _ _ _ _ xp yq zr
  change skip s + _ = _ at span
  have three : 3 = (1:Nat)+1+1 := rfl
  apply cancel (a := s.x+s.y+s.z)
  calc
    _ = s.p + (s.q-s.x+s.x) + (s.r-s.y+s.y) + (s.h-s.z+s.z) := by
      unfold cells
      simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
    _ = s.p + s.q + s.r + s.h := by rw [rejoinR xq,rejoinR yr,rejoinR zh]
    _ = _ := by
      rw [← span]
      simp only [-eq_self,three,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl

theorem turnCount (s : Box) : turnSum s = s.h+3+mingarc s := rfl

theorem areaSkip {n : Nat} (s : Poly n) : s.area = skip s.val := by
  unfold Poly.area
  rw [cellsCount _ s.property.1,s.property.2,drop]

theorem bounceMingarc {n : Nat} (s : Poly n) : s.bounce = mingarc s.val := by
  unfold Poly.bounce
  rw [turnCount,s.property.2,drop]

theorem pairStats {n : Nat} (a : NC n) :
    (toPoly a).area = a.skip ∧ (toPoly a).bounce = a.mingarc :=
  let h := arcStats n a.val a.property
  ⟨(areaSkip _).trans h.1.symm,(bounceMingarc _).trans h.2.symm⟩

theorem polySwap {n : Nat} (s : Poly n) :
    polyTau (polyTau s) = s ∧ (polyTau s).area = s.bounce ∧ (polyTau s).bounce = s.area := by
  have h := exchangeStats s.val s.property.1
  refine ⟨polyInvolution _,?_,?_⟩
  · rw [areaSkip,bounceMingarc]
    exact h.2.1
  · rw [bounceMingarc,areaSkip]
    exact h.2.2

#print axioms cellsCount
#print axioms polySwap
#print axioms pairStats
end WidthFour
