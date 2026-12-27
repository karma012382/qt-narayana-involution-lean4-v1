import WidthFour.NatTools
namespace WidthFour
open Kind
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
theorem joinCut (s : Box) (hs : Good s) : join (cut s) = s := by
  obtain ⟨xy,yz,pq,qr,rh,xp,yq,zr⟩ := hs
  unfold cut
  by_cases zp : s.z < s.p
  · rw [ite_eq_left zp]
    dsimp only [join]
    rw [rejoin xy,rejoin yz,rejoin zp,rejoin pq,rejoin qr,rejoin rh]
  rw [ite_eq_right zp]
  by_cases yp : s.y < s.p
  · rw [ite_eq_left yp]
    by_cases zq : s.z < s.q
    · rw [ite_eq_left zq]
      dsimp only [join]
      rw [rejoin xy,rejoin yp,rejoin (Nat.le_of_not_lt zp),rejoin zq,rejoin qr,rejoin rh]
    rw [ite_eq_right zq]
    dsimp only [join]
    rw [rejoin xy,rejoin yp,rejoin pq,rejoin (Nat.le_of_not_lt zq),rejoin zr,rejoin rh]
  rw [ite_eq_right yp]
  by_cases zq : s.z < s.q
  · rw [ite_eq_left zq]
    dsimp only [join]
    rw [rejoin xp,rejoin (Nat.le_of_not_lt yp),rejoin yz,rejoin zq,rejoin qr,rejoin rh]
  rw [ite_eq_right zq]
  dsimp only [join]
  rw [rejoin xp,rejoin (Nat.le_of_not_lt yp),rejoin yq,rejoin (Nat.le_of_not_lt zq),rejoin zr,rejoin rh]

theorem goodJoin (g : Gaps) : Good (join g) := by
  cases g with | mk k o a b i j t e =>
  cases k <;> dsimp only [join, Good]
  · exact ⟨(Nat.le_add_right _ _),
           (Nat.le_add_right _ _),
           (Nat.le_add_right _ _),
           (Nat.le_add_right _ _),
           (Nat.le_add_right _ _),
           (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.lt_succ_self _)) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_self _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))⟩
  · exact ⟨(Nat.le_add_right _ _),
           (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_add_right _ _),
           (Nat.le_add_right _ _),
           (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_self _)) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.lt_succ_self _)) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))⟩
  · exact ⟨(Nat.le_add_right _ _),
           (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_add_right _ _),
           (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_add_right _ _),
           (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_self _)) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))⟩
  · exact ⟨(Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_add_right _ _),
           (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_add_right _ _),
           (Nat.le_add_right _ _),
           (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_self _)) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))⟩
  · exact ⟨(Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)),
           (Nat.le_add_right _ _),
           (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)),
           (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))⟩

theorem cutJoin (g : Gaps) : cut (join g) = g := by
  cases g with | mk k o a b i j t e =>
  cases k <;> dsimp only [join, cut]
  · rw [ite_eq_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))]
    simp only [-eq_self,drop]
    rfl
  · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
        ite_eq_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)),
        ite_eq_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))]
    simp only [-eq_self,drop]
    rfl
  · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
        ite_eq_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)),
        ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _))]
    simp only [-eq_self,drop]
    rfl
  · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
        ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
        ite_eq_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))]
    simp only [-eq_self,drop]
    rfl
  · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))),
        ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
        ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _))]
    simp only [-eq_self,drop]
    rfl

theorem diff (d : Nat) {a b : Nat} (h : a = b + d) : a-b = d :=
  (congrArg (fun z => z-b) h).trans (drop b d)

theorem two : 2 = (1:Nat)+1 := rfl

theorem chartA (o a b i j t e : Nat) :
    let s := join ⟨A,o,a,b,i,j,t,e⟩
    s.h = o+a+b+1+i+j+t+e ∧
    skip s = (a+b+i) + (b+i+j) + (i+j+t) ∧
    mingarc s = j+t+e := by
  refine ⟨rfl,?_,?_⟩
  · dsimp only [skip, join]
    rw [diff (a+b+i) (a := o+a+b+1+i) (b := o+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (b+i+j) (a := o+a+b+1+i+j) (b := o+a+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (i+j+t) (a := o+a+b+1+i+j+t) (b := o+a+b+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]
  · dsimp only [mingarc, join]
    rw [ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_self _)) (Nat.le_add_right _ _))),
        ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))),
        diff (j+t+e) (a := o+a+b+1+i+j+t+e) (b := o+a+b+1+i) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]

theorem chartB1 (o a b i j t e : Nat) :
    let s := join ⟨B1,o,a,b,i,j,t,e⟩
    s.h = o+a+1+b+i+1+j+t+e ∧
    skip s = (a+b) + (b+i+1+j) + (j+t) ∧
    mingarc s = i+1+j+t+e+1+(e) := by
  refine ⟨rfl,?_,?_⟩
  · dsimp only [skip, join]
    rw [diff (a+b) (a := o+a+1+b) (b := o+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (b+i+1+j) (a := o+a+1+b+i+1+j) (b := o+a+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (j+t) (a := o+a+1+b+i+1+j+t) (b := o+a+1+b+i+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]
  · dsimp only [mingarc, join]
    rw [ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))),
        ite_eq_left (Nat.le_add_right _ _),
        diff (i+1+j+t+e) (a := o+a+1+b+i+1+j+t+e) (b := o+a+1+b) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (e) (a := o+a+1+b+i+1+j+t+e) (b := o+a+1+b+i+1+j+t) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]

theorem chartB2 (o a b i j t e : Nat) :
    let s := join ⟨B2,o,a,b,i,j,t,e⟩
    s.h = o+a+1+b+i+j+1+t+e ∧
    skip s = (a+b) + (b+i) + (t) ∧
    mingarc s = i+j+1+t+e+1+(e) := by
  refine ⟨rfl,?_,?_⟩
  · dsimp only [skip, join]
    rw [diff (a+b) (a := o+a+1+b) (b := o+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (b+i) (a := o+a+1+b+i) (b := o+a+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (t) (a := o+a+1+b+i+j+1+t) (b := o+a+1+b+i+j+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]
  · dsimp only [mingarc, join]
    rw [ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))),
        ite_eq_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
        diff (i+j+1+t+e) (a := o+a+1+b+i+j+1+t+e) (b := o+a+1+b) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (e) (a := o+a+1+b+i+j+1+t+e) (b := o+a+1+b+i+j+1+t) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]

theorem chartC (o a b i j t e : Nat) :
    let s := join ⟨C,o,a,b,i,j,t,e⟩
    s.h = o+1+a+b+i+1+j+t+e ∧
    skip s = (a) + (i+j) + (j+t) ∧
    mingarc s = b+i+1+j+t+e+2+(t+e) := by
  refine ⟨rfl,?_,?_⟩
  · dsimp only [skip, join]
    rw [diff (a) (a := o+1+a) (b := o+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (i+j) (a := o+1+a+b+i+1+j) (b := o+1+a+b+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (j+t) (a := o+1+a+b+i+1+j+t) (b := o+1+a+b+i+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]
  · dsimp only [mingarc, join]
    rw [ite_eq_left (Nat.le_add_right _ _),
        ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))),
        diff (b+i+1+j+t+e) (a := o+1+a+b+i+1+j+t+e) (b := o+1+a) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (t+e) (a := o+1+a+b+i+1+j+t+e) (b := o+1+a+b+i+1+j) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]

theorem chartD (o a b i j t e : Nat) :
    let s := join ⟨D,o,a,b,i,j,t,e⟩
    s.h = o+1+a+b+1+i+j+1+t+e ∧
    skip s = (a) + (i) + (t) ∧
    mingarc s = b+1+i+j+1+t+e+2+(j+1+t+e+1+(e)) := by
  refine ⟨rfl,?_,?_⟩
  · dsimp only [skip, join]
    rw [diff (a) (a := o+1+a) (b := o+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (i) (a := o+1+a+b+1+i) (b := o+1+a+b+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (t) (a := o+1+a+b+1+i+j+1+t) (b := o+1+a+b+1+i+j+1) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]
  · dsimp only [mingarc, join]
    rw [ite_eq_left (Nat.le_add_right _ _),
        ite_eq_left (Nat.le_add_right _ _),
        diff (b+1+i+j+1+t+e) (a := o+1+a+b+1+i+j+1+t+e) (b := o+1+a) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (j+1+t+e) (a := o+1+a+b+1+i+j+1+t+e) (b := o+1+a+b+1+i) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl),
        diff (e) (a := o+1+a+b+1+i+j+1+t+e) (b := o+1+a+b+1+i+j+1+t) (by simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl)]

#print axioms goodJoin
#print axioms cutJoin
#print axioms joinCut
#print axioms chartD
end WidthFour
