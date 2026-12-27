import WidthFour.Arcs
import WidthFour.NatTools
namespace WidthFour
set_option linter.unusedSimpArgs false

def Order (n x y z p q r : Nat) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ p < q ∧ q < r ∧ r ≤ n ∧ x < p ∧ y < q ∧ z < r

def pack (n x y z p q r : Nat) : Box := ⟨x-1,y-2,z-3,p-1,q-2,r-3,n-3⟩

def Matched (n x y z p q r : Nat) (s : Arcs) :=
  Partition n s ∧ coords n s = pack n x y z p q r ∧
  s.x = x ∧ s.y = y ∧ s.z = z ∧ s.i+s.j+s.k = p+q+r

theorem matchFacts {n x y z p q r : Nat} (h : Order n x y z p q r) :
    Matched n x y z p q r (matchEnds x y z p q r) := by
  obtain ⟨ox,xy,yz,pq,qr,rn,xp,yq,zr⟩ := h
  have pr := Nat.lt_trans pq qr
  have qn := Nat.le_trans (Nat.le_of_lt qr) rn
  have pn := Nat.le_trans (Nat.le_of_lt pq) qn
  have xr := Nat.lt_trans xp pr
  have xq := Nat.lt_trans xp pq
  have yr := Nat.lt_trans yq qr
  unfold matchEnds
  by_cases zp : z < p
  · rw [ite_eq_left zp]
    refine ⟨⟨ox,xy,yz,xr,yq,zp,rn,qn,pn,.inr qr,.inr pr,.inr pq⟩,?_,rfl,rfl,rfl,?_⟩
    · dsimp only [coords]
      rw [ite_eq_right (Nat.lt_asymm qr),ite_eq_right (Nat.lt_asymm pr),
          ite_eq_right (Nat.lt_asymm pq)]
      rfl
    · dsimp only
      simp only [-eq_self,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
  rw [ite_eq_right zp]
  have pz := Nat.le_of_not_lt zp
  by_cases yp : y < p
  · rw [ite_eq_left yp]
    by_cases zq : z < q
    · rw [ite_eq_left zq]
      refine ⟨⟨ox,xy,yz,xr,yp,zq,rn,pn,qn,.inr pr,.inr qr,.inl pz⟩,?_,rfl,rfl,rfl,?_⟩
      · dsimp only [coords]
        rw [ite_eq_right (Nat.lt_asymm pr),ite_eq_right (Nat.lt_asymm qr),ite_eq_left pq]
        rfl
      · dsimp only
        simp only [-eq_self,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
    rw [ite_eq_right zq]
    have qz := Nat.le_of_not_lt zq
    refine ⟨⟨ox,xy,yz,xq,yp,zr,qn,pn,rn,.inr pq,.inl qz,.inl pz⟩,?_,rfl,rfl,rfl,?_⟩
    · dsimp only [coords]
      rw [ite_eq_right (Nat.lt_asymm pq),ite_eq_left qr]
      rfl
    · dsimp only
      simp only [-eq_self,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
  rw [ite_eq_right yp]
  have py := Nat.le_of_not_lt yp
  by_cases zq : z < q
  · rw [ite_eq_left zq]
    refine ⟨⟨ox,xy,yz,xp,yr,zq,pn,rn,qn,.inl py,.inl pz,.inr qr⟩,?_,rfl,rfl,rfl,?_⟩
    · dsimp only [coords]
      rw [ite_eq_left pr,ite_eq_right (Nat.lt_asymm qr)]
      rfl
    · dsimp only
      simp only [-eq_self,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
  rw [ite_eq_right zq]
  refine ⟨⟨ox,xy,yz,xp,yq,zr,pn,qn,rn,.inl py,.inl pz,.inl (Nat.le_of_not_lt zq)⟩,
           ?_,rfl,rfl,rfl,rfl⟩
  dsimp only [coords]
  rw [ite_eq_left pq,ite_eq_left qr]
  rfl

theorem matchComplete {n : Nat} (s : Arcs) (h : Partition n s) :
    ∃ p q r, Order n s.x s.y s.z p q r ∧ matchEnds s.x s.y s.z p q r = s := by
  obtain ⟨ox,xy,yz,xi,yj,zk,inn,jn,kn,ij,ik,jk⟩ := h
  cases ij with
  | inl iy =>
    have iz := Nat.le_trans iy (Nat.le_of_lt yz)
    have ij' := Nat.lt_of_le_of_lt iy yj
    have ik' := Nat.lt_of_le_of_lt iz zk
    cases jk with
    | inl jz =>
      refine ⟨s.i,s.j,s.k,⟨ox,xy,yz,ij',Nat.lt_of_le_of_lt jz zk,kn,xi,yj,zk⟩,?_⟩
      unfold matchEnds
      rw [ite_eq_right (Nat.not_lt_of_ge iz),ite_eq_right (Nat.not_lt_of_ge iy),
          ite_eq_right (Nat.not_lt_of_ge jz)]
    | inr kj =>
      refine ⟨s.i,s.k,s.j,⟨ox,xy,yz,ik',kj,jn,xi,Nat.lt_trans yz zk,Nat.lt_trans zk kj⟩,?_⟩
      unfold matchEnds
      rw [ite_eq_right (Nat.not_lt_of_ge iz),ite_eq_right (Nat.not_lt_of_ge iy),ite_eq_left zk]
  | inr ji =>
    have xj := Nat.lt_trans xy yj
    cases jk with
    | inl jz =>
      cases ik with
      | inl iz =>
        refine ⟨s.j,s.i,s.k,⟨ox,xy,yz,ji,Nat.lt_of_le_of_lt iz zk,kn,xj,Nat.lt_trans yj ji,zk⟩,?_⟩
        unfold matchEnds
        rw [ite_eq_right (Nat.not_lt_of_ge jz),ite_eq_left yj,ite_eq_right (Nat.not_lt_of_ge iz)]
      | inr ki =>
        refine ⟨s.j,s.k,s.i,⟨ox,xy,yz,Nat.lt_of_le_of_lt jz zk,ki,inn,xj,
                              Nat.lt_trans yz zk,Nat.lt_trans zk ki⟩,?_⟩
        unfold matchEnds
        rw [ite_eq_right (Nat.not_lt_of_ge jz),ite_eq_left yj,ite_eq_left zk]
    | inr kj =>
      refine ⟨s.k,s.j,s.i,⟨ox,xy,yz,kj,ji,inn,Nat.lt_trans xy (Nat.lt_trans yz zk),
                           yj,Nat.lt_trans zk (Nat.lt_trans kj ji)⟩,?_⟩
      unfold matchEnds
      rw [ite_eq_left zk]

theorem boxOrder (s : Box) (h : Good s) :
    Order (s.h+3) (s.x+1) (s.y+2) (s.z+3) (s.p+1) (s.q+2) (s.r+3) := by
  obtain ⟨xy,yz,pq,qr,rh,xp,yq,zr⟩ := h
  exact ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.succ_le_succ (Nat.succ_le_succ xy),
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ yz)),
    Nat.succ_le_succ (Nat.succ_le_succ pq),
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ qr)),
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ rh)),
    Nat.succ_le_succ xp,Nat.succ_le_succ (Nat.succ_le_succ yq),
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ zr))⟩

theorem packOrder {n x y z p q r : Nat} (h : Order n x y z p q r) :
    let s := pack n x y z p q r
    Good s ∧ s.h+3 = n ∧ links s = matchEnds x y z p q r := by
  obtain ⟨ox,xy,yz,pq,qr,rn,xp,yq,zr⟩ := h
  have oy : 2 ≤ y := Nat.le_trans (Nat.succ_le_succ ox) xy
  have oz : 3 ≤ z := Nat.le_trans (Nat.succ_le_succ oy) yz
  have op : 1 ≤ p := Nat.le_trans ox (Nat.le_of_lt xp)
  have oq : 2 ≤ q := Nat.le_trans oy (Nat.le_of_lt yq)
  have orr : 3 ≤ r := Nat.le_trans oz (Nat.le_of_lt zr)
  have on : 3 ≤ n := Nat.le_trans orr rn
  dsimp only [pack,Good,links]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rejoinR on,?_⟩
  · apply Nat.le_of_succ_le_succ; apply Nat.le_of_succ_le_succ
    change ((x-1)+1)+1 ≤ (y-2)+2
    rw [rejoinR ox,rejoinR oy]; exact xy
  · apply Nat.le_of_succ_le_succ; apply Nat.le_of_succ_le_succ; apply Nat.le_of_succ_le_succ
    change ((y-2)+2)+1 ≤ (z-3)+3
    rw [rejoinR oy,rejoinR oz]; exact yz
  · apply Nat.le_of_succ_le_succ; apply Nat.le_of_succ_le_succ
    change ((p-1)+1)+1 ≤ (q-2)+2
    rw [rejoinR op,rejoinR oq]; exact pq
  · apply Nat.le_of_succ_le_succ; apply Nat.le_of_succ_le_succ; apply Nat.le_of_succ_le_succ
    change ((q-2)+2)+1 ≤ (r-3)+3
    rw [rejoinR oq,rejoinR orr]; exact qr
  · apply Nat.le_of_succ_le_succ; apply Nat.le_of_succ_le_succ; apply Nat.le_of_succ_le_succ
    change (r-3)+3 ≤ (n-3)+3
    rw [rejoinR orr,rejoinR on]; exact rn
  · exact Nat.lt_of_add_lt_add_right (n := 1) (by rw [rejoinR ox,rejoinR op]; exact xp)
  · exact Nat.lt_of_add_lt_add_right (n := 2) (by rw [rejoinR oy,rejoinR oq]; exact yq)
  · exact Nat.lt_of_add_lt_add_right (n := 3) (by rw [rejoinR oz,rejoinR orr]; exact zr)
  · rw [rejoinR ox,rejoinR oy,rejoinR oz,rejoinR op,rejoinR oq,rejoinR orr]

theorem arcCoordinates (n : Nat) (s : Arcs) (h : Partition n s) :
    Good (coords n s) ∧ (coords n s).h+3 = n ∧ links (coords n s) = s := by
  obtain ⟨p,q,r,o,hs⟩ := matchComplete s h
  have f := (matchFacts o).2.1
  rw [hs] at f
  rw [f]
  exact ⟨(packOrder o).1,(packOrder o).2.1,(packOrder o).2.2.trans hs⟩

theorem boxCoordinates (s : Box) (h : Good s) :
    Partition (s.h+3) (links s) ∧ coords (s.h+3) (links s) = s :=
  ⟨(matchFacts (boxOrder s h)).1,(matchFacts (boxOrder s h)).2.1⟩

#print axioms arcCoordinates
#print axioms boxCoordinates
end WidthFour
