import WidthFive.Assembly
namespace WidthFive
set_option maxHeartbeats 2000000
attribute [local irreducible] straighten undo stage unstage cut join

theorem encode (s : Box) (h : Good s) :
    Clear (Ψ5 s) ∧ Ψ5_inv (Ψ5 s) = s ∧ Weighs (Ψ5 s) s := by
  obtain ⟨g,a⟩ := fwdCut _ h
  obtain ⟨i,b,w⟩ := fwdStage _ g
  obtain ⟨j,c,t⟩ := straightenOK _ i
  rw [a] at w
  refine ⟨j,?_,(congrArg Nat.succ t.1).trans w.1,t.2.1.trans w.2.1,t.2.2.trans w.2.2⟩
  unfold Ψ5_inv Ψ5
  rw [c,b,a]

theorem decode (l : Bag) (h : Clear l) :
    Good (Ψ5_inv l) ∧ Ψ5 (Ψ5_inv l) = l ∧ Weighs l (Ψ5_inv l) := by
  obtain ⟨g,a⟩ := undoOK _ h
  obtain ⟨i,b⟩ := revStage _ g
  obtain ⟨j,c⟩ := revCut _ i
  have back : Ψ5 (Ψ5_inv l) = l := by
    unfold Ψ5_inv Ψ5
    rw [c,b,a]
  have p := (encode (Ψ5_inv l) j).2.2
  rw [back] at p
  exact ⟨j,back,p⟩

attribute [local irreducible] Ψ5 Ψ5_inv
theorem forward {n : Nat} {s : Box} (h : Valid5 n s) :
    Hex5 n (Ψ5 s) ∧ Ψ5_inv (Ψ5 s) = s ∧ Weighs (Ψ5 s) s :=
  let v := encode _ h.1
  ⟨⟨v.1,(congrArg (· + 4) v.2.2.1).trans h.2⟩,v.2⟩
theorem backward {n : Nat} {l : Bag} (h : Hex5 n l) :
    Valid5 n (Ψ5_inv l) ∧ Ψ5 (Ψ5_inv l) = l ∧ Weighs l (Ψ5_inv l) :=
  let v := decode _ h.1
  ⟨⟨v.1,(congrArg (· + 4) v.2.2.1.symm).trans h.2⟩,v.2⟩

theorem exchange {n : Nat} {s : Box} (h : Valid5 n s) :
    Valid5 n (Φ5 s) ∧ Φ5 (Φ5 s) = s ∧
      skip (Φ5 s) = mingarc s ∧ mingarc (Φ5 s) = skip s := by
  obtain ⟨g,a,w⟩ := forward h
  obtain ⟨i,b,t⟩ := backward (reflectValid n _ g)
  refine ⟨i,?_,t.2.1.symm.trans ((reflectQ _).trans w.2.2),t.2.2.symm.trans ((reflectT _).trans w.2.1)⟩
  unfold Φ5
  rw [b,reflectTwice,a]

theorem subEq {A : Type} {p : A → Prop} {x y : Subtype p} (e : x.val = y.val) : x = y := by
  cases x; cases y; cases e; rfl

def toHex {n : Nat} (x : NC n) : Hex n := ⟨Ψ5 x.val,(forward x.property).1⟩
def fromHex {n : Nat} (y : Hex n) : NC n := ⟨Ψ5_inv y.val,(backward y.property).1⟩
def mirror {n : Nat} (y : Hex n) : Hex n := ⟨reflect y.val,reflectValid n _ y.property⟩
def τ {n : Nat} (x : NC n) : NC n := fromHex (mirror (toHex x))
theorem leftInverse {n : Nat} (x : NC n) : fromHex (toHex x) = x :=
  subEq (forward x.property).2.1
theorem rightInverse {n : Nat} (y : Hex n) : toHex (fromHex y) = y :=
  subEq (backward y.property).2.1
theorem involution {n : Nat} (x : NC n) : τ (τ x) = x := subEq (exchange x.property).2.1
theorem swapSkip {n : Nat} (x : NC n) : skip (τ x).val = mingarc x.val :=
  (exchange x.property).2.2.1
theorem swapMingarc {n : Nat} (x : NC n) : mingarc (τ x).val = skip x.val :=
  (exchange x.property).2.2.2

#print axioms forward
#print axioms backward
#print axioms exchange
#print axioms leftInverse
#print axioms rightInverse
#print axioms involution
end WidthFive
