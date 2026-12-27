import WidthSix.Cover
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def τ6 (s : Box) : Box := decode (visit (encode s))

theorem six {s : Box} (g : Good s) :
    Good (τ6 s) ∧ (τ6 s).h = s.h ∧ τ6 (τ6 s) = s ∧
    skip (τ6 s) = mingarc s ∧ mingarc (τ6 s) = skip s := by
  obtain ⟨_,ok,r,_,inv,hd,ha,hb⟩ := everyFront s g
  obtain ⟨ok',r',back,sw⟩ := firstReturn ok r
  have hb' : Rel (τ6 s) (visit (encode s)) := everyBack ok' r'
  obtain ⟨gg,_,_,enc,_,d,a,b⟩ := hb'
  refine ⟨gg,?_,?_,?_,?_⟩
  · rw [d,sw,hd]; rfl
  · change decode (visit (encode (τ6 s))) = s
    rw [enc,back,inv]
  · rw [a,sw,hb]; rfl
  · rw [b,sw,ha]; rfl

theorem exchange {n : Nat} {s : Box} (h : Valid6 n s) :
    Valid6 n (τ6 s) ∧ τ6 (τ6 s) = s ∧ skip (τ6 s) = mingarc s ∧
    mingarc (τ6 s) = skip s ∧ area (τ6 s) = bounce s ∧ bounce (τ6 s) = area s := by
  obtain ⟨g,d,i,a,b⟩ := six h.1
  refine ⟨⟨g,by rw [d,h.2]⟩,i,a,b,?_,?_⟩
  · rw [area,bounce,d,a]
  · rw [bounce,area,d,b]

theorem involution (n : Nat) (s : Box) (h : Valid6 n s) :
    Valid6 n (τ6 s) ∧ τ6 (τ6 s) = s := ⟨(exchange h).1,(exchange h).2.1⟩

def witness (n : Nat) : Box := ⟨0,0,0,0,0,1,1,1,1,1,n-5⟩
theorem present (n : Nat) (h : 6 ≤ n) : Valid6 n (witness n) := by
  obtain ⟨k,e⟩ := Nat.le.dest h
  have z : 6+k = 5+(1+k) := Nat.add_assoc 5 1 k
  rw [← e,z]
  unfold Valid6 Good witness
  dsimp only
  rw [WidthFour.drop]
  exact ⟨⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,
    Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_add_right _ _,
    Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩,Nat.add_comm _ _⟩

#print axioms six
#print axioms exchange
#print axioms involution
#print axioms present
end WidthSix
