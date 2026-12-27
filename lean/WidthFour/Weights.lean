import WidthFour.Stage
namespace WidthFour
open Kind
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

def Weight (l r : Bag) := mass l = mass r ∧ wtQ l = wtQ r ∧ wtT l = wtT r
def Weighs (l : Bag) (s : Box) :=
  mass l + 1 = s.h ∧ wtQ l = skip s ∧ wtT l = mingarc s

theorem Weight.transfer {l r : Bag} {s : Box} (h : Weight l r) (t : Weighs r s) : Weighs l s :=
  ⟨(congrArg Nat.succ h.1).trans t.1,h.2.1.trans t.2.1,h.2.2.trans t.2.2⟩

theorem reflWeight (l : Bag) : Weight l l := ⟨rfl,rfl,rfl⟩

theorem stageWeight (g : Gaps) : Weighs (stage g) (join g) := by
  cases g with | mk k o a b i j t e =>
  cases k with
  | A =>
    obtain ⟨h,q,r⟩ := chartA o a b i j t e
    unfold Weighs
    rw [h,q,r]
    refine ⟨?_,?_,?_⟩ <;> dsimp only [stage,mass,wtQ,wtT] <;>
      simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
  | B1 =>
    obtain ⟨h,q,r⟩ := chartB1 o a b i j t e
    unfold Weighs
    rw [h,q,r]
    obtain ⟨m, he | he⟩ := split2 i
    · rw [he,stageB1e]
      refine ⟨?_,?_,?_⟩ <;> dsimp only [mass,wtQ,wtT] <;>
        simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
    · rw [he,stageB1o]
      refine ⟨?_,?_,?_⟩ <;> dsimp only [mass,wtQ,wtT] <;>
        simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
  | B2 =>
    obtain ⟨h,q,r⟩ := chartB2 o a b i j t e
    unfold Weighs
    rw [h,q,r]
    obtain ⟨m, he | he⟩ := split2 i
    · rw [he,stageB2e]
      refine ⟨?_,?_,?_⟩ <;> dsimp only [mass,wtQ,wtT] <;>
        simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
    · rw [he,stageB2o]
      refine ⟨?_,?_,?_⟩ <;> dsimp only [mass,wtQ,wtT] <;>
        simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
  | C =>
    obtain ⟨h,q,r⟩ := chartC o a b i j t e
    unfold Weighs
    rw [h,q,r]
    cases j with
    | zero =>
      have hz : stage ⟨C,o,a,b,i,0,t,e⟩ = ⟨o,a,b,0,e,i,t,0,0,1⟩ := rfl
      rw [hz]
      refine ⟨?_,?_,?_⟩ <;> dsimp only [mass,wtQ,wtT] <;>
        simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
    | succ j =>
      rw [stageC]
      refine ⟨?_,?_,?_⟩ <;> dsimp only [mass,wtQ,wtT] <;>
        simp only [-eq_self,two,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
  | D =>
    obtain ⟨h,q,r⟩ := chartD o a b i j t e
    unfold Weighs
    rw [h,q,r]
    refine ⟨?_,?_,?_⟩ <;> dsimp only [stage,mass,wtQ,wtT] <;>
      simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl

theorem reflectTwice (l : Bag) : reflect (reflect l) = l := rfl

theorem reflectMass (l : Bag) : mass (reflect l) = mass l := by
  dsimp only [mass,reflect]
  simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl

theorem reflectQ (l : Bag) : wtQ (reflect l) = wtT l := rfl
theorem reflectT (l : Bag) : wtT (reflect l) = wtQ l := rfl

theorem Weight.flip {l r : Bag} (h : Weight l r) : Weight (reflect l) (reflect r) :=
  ⟨(reflectMass l).trans (h.1.trans (reflectMass r).symm),h.2.2,h.2.1⟩

theorem flipBase {l : Bag} (h : Base l) : Base (reflect l) :=
  ⟨Or.symm h.1,h.2.2,h.2.1⟩

theorem reflectClear (l : Bag) (h : Clear l) : Clear (reflect l) :=
  ⟨Or.symm h.1,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩

#print axioms stageWeight
#print axioms reflectMass
#print axioms reflectClear
end WidthFour
