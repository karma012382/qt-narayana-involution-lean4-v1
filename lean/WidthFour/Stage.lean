import WidthFour.Charts
namespace WidthFour
open Kind
set_option linter.unusedSimpArgs false

def Base (l : Bag) := Free l.d l.f ∧ Free l.d l.u ∧ Free l.f l.v
def Wings (l : Bag) := Free l.d l.e ∧ Free l.f l.c
def Initial (l : Bag) := Base l ∧ Wings l ∧ Free l.c (l.u-1)
def Middle (l : Bag) := Base l ∧ Wings l ∧ (l.u = 0 ∨ Free l.v l.w)
def Right (l : Bag) := Base l ∧ Free l.f l.c ∧ Free l.v l.w

theorem Free.left {x y : Nat} (h : Free x y) (hy : y ≠ 0) : x = 0 :=
  h.elim id (fun e => False.elim (hy e))
theorem Free.right {x y : Nat} (h : Free x y) (hx : x ≠ 0) : y = 0 :=
  h.elim (fun e => False.elim (hx e)) id

theorem stageB1e (o a b m j t e : Nat) :
    stage ⟨B1,o,a,b,m+m,j,t,e⟩ = ⟨o,a,m,b,e,t,1,m+j,0,0⟩ := by
  dsimp only [stage]
  rw [halvesEven,ite_eq_left (Eq.refl (m+m))]

theorem stageB1o (o a b m j t e : Nat) :
    stage ⟨B1,o,a,b,m+m+1,j,t,e⟩ = ⟨o,a,m,b,e+1,t,0,m+1+j,0,0⟩ := by
  dsimp only [stage]
  rw [halvesOdd,ite_eq_right (notSame _)]

theorem stageB2e (o a b m j t e : Nat) :
    stage ⟨B2,o,a,b,m+m,j,t,e⟩ = ⟨o,a,m+j,b,e+1,t,0,m,0,0⟩ := by
  dsimp only [stage]
  rw [halvesEven,ite_eq_left (Eq.refl (m+m))]

theorem stageB2o (o a b m j t e : Nat) :
    stage ⟨B2,o,a,b,m+m+1,j,t,e⟩ = ⟨o,a,m+1+j,b,e,t,1,m,0,0⟩ := by
  dsimp only [stage]
  rw [halvesOdd,ite_eq_right (notSame _)]

theorem stageC (o a b i j t e : Nat) :
    stage ⟨C,o,a,b,i,j+1,t,e⟩ = ⟨o,a,b,0,e,i,t+2,j,0,0⟩ := by
  dsimp only [stage]
  rw [ite_eq_right (nz _)]
  rfl

theorem initStage (g : Gaps) : Initial (stage g) := by
  cases g with | mk k o a b i j t e =>
  cases k with
  | A => exact ⟨⟨.inr rfl,.inr rfl,.inl rfl⟩,⟨.inr rfl,.inl rfl⟩,.inr rfl⟩
  | B1 =>
    obtain ⟨m, h | h⟩ := split2 i
    · rw [h,stageB1e]
      exact ⟨⟨.inl rfl,.inl rfl,.inl rfl⟩,⟨.inl rfl,.inl rfl⟩,.inr rfl⟩
    · rw [h,stageB1o]
      exact ⟨⟨.inl rfl,.inl rfl,.inl rfl⟩,⟨.inl rfl,.inl rfl⟩,.inr rfl⟩
  | B2 =>
    obtain ⟨m, h | h⟩ := split2 i
    · rw [h,stageB2e]
      exact ⟨⟨.inl rfl,.inl rfl,.inl rfl⟩,⟨.inl rfl,.inl rfl⟩,.inr rfl⟩
    · rw [h,stageB2o]
      exact ⟨⟨.inl rfl,.inl rfl,.inl rfl⟩,⟨.inl rfl,.inl rfl⟩,.inr rfl⟩
  | C =>
    cases j with
    | zero => exact ⟨⟨.inl rfl,.inl rfl,.inr rfl⟩,⟨.inl rfl,.inr rfl⟩,.inl rfl⟩
    | succ j =>
      rw [stageC]
      exact ⟨⟨.inl rfl,.inl rfl,.inl rfl⟩,⟨.inl rfl,.inl rfl⟩,.inl rfl⟩
  | D => exact ⟨⟨.inl rfl,.inl rfl,.inr rfl⟩,⟨.inl rfl,.inr rfl⟩,.inl rfl⟩

theorem readStage (g : Gaps) : read (stage g) = g := by
  cases g with | mk k o a b i j t e =>
  cases k with
  | A => rfl
  | B1 =>
    obtain ⟨m, h | h⟩ := split2 i
    · rw [h,stageB1e]
      change (if m ≤ m+j then _ else _) = _
      rw [ite_eq_left (Nat.le_add_right _ _), drop]
    · rw [h,stageB1o]
      change (if m < m+1+j then _ else _) = _
      rw [ite_eq_left (show m < m+1+j from Nat.le_add_right _ _), drop]
      rfl
  | B2 =>
    obtain ⟨m, h | h⟩ := split2 i
    · rw [h,stageB2e]
      change (if m+j < m then _ else _) = _
      rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),drop]
      rfl
    · rw [h,stageB2o]
      change (if m+1+j ≤ m then _ else _) = _
      rw [ite_eq_right (Nat.not_le_of_lt (show m < m+1+j from Nat.le_add_right _ _)),drop]
  | C =>
    cases j with
    | zero => rfl
    | succ j => rw [stageC]; rfl
  | D => rfl

theorem stageRead (l : Bag) (hl : Initial l) : stage (read l) = l := by
  cases l with | mk o a b c e w u v d f =>
  obtain ⟨⟨df,du,fv⟩,⟨de,fc⟩,cu⟩ := hl
  change Free d f at df
  change Free d u at du
  change Free f v at fv
  change Free d e at de
  change Free f c at fc
  change Free c (u-1) at cu
  cases f with
  | succ f =>
    have hd := df.left (nz f)
    have hv := fv.right (nz f)
    have hc := fc.right (nz f)
    subst d; subst v; subst c
    cases f <;> rfl
  | zero =>
    cases u with
    | zero =>
      cases e with
      | zero => rfl
      | succ e =>
        have hd := de.left (nz e)
        subst d
        change stage (if b < v then _ else _) = _
        by_cases h : b < v
        · rw [ite_eq_left h,stageB1o,rejoin h]
          rfl
        · rw [ite_eq_right h,stageB2e,rejoin (Nat.le_of_not_lt h)]
          rfl
    | succ u =>
      have hd := du.left (nz u)
      subst d
      cases u with
      | zero =>
        change stage (if b ≤ v then _ else _) = _
        by_cases h : b ≤ v
        · rw [ite_eq_left h,stageB1e,rejoin h]
        · rw [ite_eq_right h,stageB2o,rejoin (Nat.lt_of_not_le h)]
      | succ u =>
        have hc := cu.left (nz u)
        subst c
        exact stageC o a b w v u e

#print axioms stageRead
#print axioms readStage
#print axioms initStage
end WidthFour
