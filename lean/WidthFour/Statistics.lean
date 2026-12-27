import WidthFour.Matching
import WidthFour.Exchange
namespace WidthFour
set_option linter.unusedSimpArgs false

theorem spanSum (x y z i j k : Nat) (xi : x < i) (yj : y < j) (zk : z < k) :
    ((i-(x+1))+(j-(y+1))+(k-(z+1))) + ((x+1)+(y+1)+(z+1)) = i+j+k := by
  calc
    _ = (i-(x+1)+(x+1)) + (j-(y+1)+(y+1)) + (k-(z+1)+(z+1)) := by
      simp only [-eq_self,two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] <;> rfl
    _ = _ := by rw [rejoinR xi,rejoinR yj,rejoinR zk]

theorem matchSkip {n x y z p q r : Nat} (h : Order n x y z p q r) :
    arcSkip (matchEnds x y z p q r) = (p-(x+1)) + (q-(y+1)) + (r-(z+1)) := by
  have f := matchFacts h
  generalize matchEnds x y z p q r = s at f ⊢
  obtain ⟨⟨_,_,_,xi,yj,zk,_⟩,_,sx,sy,sz,sm⟩ := f
  obtain ⟨_,_,_,_,_,_,xp,yq,zr⟩ := h
  apply cancel (a := (x+1)+(y+1)+(z+1))
  have lhs := spanSum _ _ _ _ _ _ xi yj zk
  change arcSkip s + _ = _ at lhs
  rw [sx,sy,sz] at lhs
  exact lhs.trans (sm.trans (spanSum _ _ _ _ _ _ xp yq zr).symm)

theorem linksSkip (s : Box) (h : Good s) : arcSkip (links s) = skip s := by
  unfold links
  rw [matchSkip (boxOrder s h)]
  change (s.p+1-((s.x+1)+1)) + (s.q+2-((s.y+1)+2)) + (s.r+3-((s.z+1)+3)) = _
  rw [dropBothR,dropBothR,dropBothR]
  rfl

theorem starts (s : Box) :
    (links s).x = s.x+1 ∧ (links s).y = s.y+2 ∧ (links s).z = s.z+3 := by
  unfold links matchEnds
  split
  · exact ⟨rfl,rfl,rfl⟩
  · split <;> split <;> exact ⟨rfl,rfl,rfl⟩

theorem advance {x r : Nat} (h : x ≤ r) : insertHole x r = r+1 := by
  unfold insertHole; rw [ite_eq_left h]

theorem stay {x r : Nat} (h : r < x) : insertHole x r = r := by
  unfold insertHole; rw [ite_eq_right (Nat.not_le_of_lt h)]

theorem lastMax (s : Box) (h : Good s) : maximumAt (links s) s.r = s.r+3 := by
  obtain ⟨xy,yz,_,_,_,_,_,zr⟩ := h
  have yr := Nat.lt_of_le_of_lt yz zr
  obtain ⟨x,y,z⟩ := starts s
  unfold maximumAt
  rw [x,y,z,advance (Nat.lt_of_le_of_lt xy yr),advance (Nat.succ_le_succ yr),
      advance (Nat.succ_le_succ (Nat.succ_le_succ zr))]

theorem nextMax (s : Box) (r : Nat) (xy : s.x ≤ s.y) (yr : s.y < r) :
    maximumAt (links s) r = if r ≤ s.z then r+2 else r+3 := by
  obtain ⟨x,y,z⟩ := starts s
  unfold maximumAt
  rw [x,y,z,advance (Nat.lt_of_le_of_lt xy yr),advance (Nat.succ_le_succ yr)]
  by_cases h : r ≤ s.z
  · rw [ite_eq_left h]
    exact stay (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ h)))
  rw [ite_eq_right h]
  exact advance (Nat.succ_le_succ (Nat.succ_le_succ (Nat.lt_of_not_le h)))

theorem firstMax (s : Box) (xp : s.x < s.p) (py : s.p ≤ s.y) (yz : s.y ≤ s.z) :
    maximumAt (links s) s.p = s.p+1 := by
  obtain ⟨x,y,z⟩ := starts s
  unfold maximumAt
  rw [x,y,z,advance xp,stay (Nat.succ_le_succ (Nat.succ_le_succ py))]
  exact stay (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_succ_of_le (Nat.le_trans py yz))))

theorem growSub {a b : Nat} (h : b ≤ a) (d : Nat) : a+d-b = a-b+d := by
  apply diff
  rw [← Nat.add_assoc,rejoin h]

theorem sub1 {a b : Nat} (h : b ≤ a) : a+3-(b+1) = a-b+2 :=
  (dropBothR (a+2) b 1).trans (growSub h 2)
theorem sub2 {a b : Nat} (h : b ≤ a) : a+3-(b+2) = a-b+1 :=
  (dropBothR (a+1) b 2).trans (growSub h 1)

theorem linksMingarc (s : Box) (h : Good s) :
    arcMingarc (s.h+3) (links s) = mingarc s := by
  obtain ⟨_,y,z⟩ := starts s
  have last := lastMax s h
  have coord := (boxCoordinates _ h).2
  obtain ⟨xy,yz,pq,qr,rh,xp,yq,_⟩ := h
  have qh := Nat.le_trans qr rh
  have ph := Nat.le_trans pq qh
  dsimp only [arcMingarc,mingarc]
  rw [coord,y,z,last,nextMax s s.q xy yq,dropBothR s.h s.r 3]
  by_cases py : s.p ≤ s.y
  · rw [firstMax s xp py yz,ite_eq_left py,ite_eq_left (show s.p+1 < s.y+2 from
        Nat.succ_le_succ (Nat.succ_le_succ py)),sub1 ph]
    by_cases qz : s.q ≤ s.z
    · rw [ite_eq_left qz,ite_eq_left (show s.q+2 < s.z+3 from
          Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ qz))),sub2 qh,ite_eq_left qz]
    rw [ite_eq_right qz,ite_eq_right (Nat.not_lt_of_ge
      (show s.z+3 ≤ s.q+3 from Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.le_of_lt (Nat.lt_of_not_le qz)))))),dropBothR,ite_eq_right qz]
  have yp := Nat.lt_of_not_le py
  have yp2 : s.y+2 ≤ s.p+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_of_lt yp))
  rw [ite_eq_right py,nextMax s s.p xy yp]
  by_cases pz : s.p ≤ s.z
  · rw [ite_eq_left pz,ite_eq_right (Nat.not_lt_of_ge yp2),ite_eq_left
        (show s.p+2 < s.z+3 from Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ pz))),sub2 ph,ite_eq_left pz]
  have zp : s.z+3 ≤ s.p+3 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.le_of_lt (Nat.lt_of_not_le pz))))
  rw [ite_eq_right pz,ite_eq_right (Nat.not_lt_of_ge (Nat.le_succ_of_le yp2)),
      ite_eq_right (Nat.not_lt_of_ge zp),dropBothR,ite_eq_right pz]

theorem arcStats (n : Nat) (s : Arcs) (h : Partition n s) :
    arcSkip s = skip (coords n s) ∧ arcMingarc n s = mingarc (coords n s) := by
  obtain ⟨g,hgt,back⟩ := arcCoordinates n s h
  have a := linksSkip _ g
  have b := linksMingarc _ g
  rw [back] at a
  rw [hgt,back] at b
  exact ⟨a,b⟩

#print axioms matchSkip
#print axioms linksSkip
#print axioms linksMingarc
#print axioms arcStats
end WidthFour
