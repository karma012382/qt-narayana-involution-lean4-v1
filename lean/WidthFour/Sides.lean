import WidthFour.Transfer
namespace WidthFour

theorem Free.minEq {x y : Nat} (h : Free x y) : min x y = 0 := h.shift 0

theorem Free.reduce {x y : Nat} (h : Free x y) (m : Nat) : Free x (y-m) := by
  cases h with
  | inl e => exact .inl e
  | inr e => exact .inr (by rw [e,Nat.zero_sub])

theorem Free.inc {x y m : Nat} (h : Free x y) (t : x ≠ 0 → m = 0) :
    Free x (y+m) := by
  by_cases hx : x = 0
  · exact .inl hx
  · exact .inr (by rw [t hx,h.right hx])

def InR (l : Bag) := Base l ∧ Free l.d l.e ∧ (l.u = 0 ∨ Free l.v l.w)
def OutR (l : Bag) := Base l ∧ Free l.v l.w

theorem sideOut (l : Bag) (h : InR l) : OutR (moveR l) := by
  obtain ⟨⟨df,du,fv⟩,_,tri⟩ := h
  have f : l.f ≠ 0 → min l.v l.w = 0 :=
    fun e => (show Free l.v l.w from .inl (fv.right e)).minEq
  have u : l.u ≠ 0 → min l.v l.w = 0 :=
    fun e => (show Free l.v l.w from tri.elim (fun t => False.elim (e t)) id).minEq
  exact ⟨⟨Or.symm (Free.inc (Or.symm df) f),Or.symm (Free.inc (Or.symm du) u),
          fv.reduce _⟩,residue _ _⟩

theorem sideIn (l : Bag) (h : OutR l) : InR (undoR l) := by
  obtain ⟨⟨df,du,fv⟩,vw⟩ := h
  have f : l.f ≠ 0 → min l.d l.e = 0 :=
    fun e => (show Free l.d l.e from .inl (df.left e)).minEq
  refine ⟨⟨Or.symm (Free.reduce (Or.symm df) _),Or.symm (Free.reduce (Or.symm du) _),
            fv.inc f⟩,residue _ _,?_⟩
  by_cases u : l.u = 0
  · exact .inl u
  have m := (show Free l.d l.e from .inl (du.left u)).minEq
  right
  dsimp only [undoR]
  rw [m]
  exact vw

theorem sideLeftInv (l : Bag) (h : InR l) : undoR (moveR l) = l := by
  dsimp only [undoR,moveR]
  rw [h.2.1.shift, dropR, dropR, rejoinR (minX _ _), rejoinR (minY _ _)]

theorem sideRightInv (l : Bag) (h : OutR l) : moveR (undoR l) = l := by
  dsimp only [undoR,moveR]
  rw [h.2.shift, dropR, dropR, rejoinR (minX _ _), rejoinR (minY _ _)]

theorem midIn {l : Bag} (h : Middle l) : InR l := ⟨h.1,h.2.1.1,h.2.2⟩
theorem rightOut {l : Bag} (h : Right l) : OutR l := ⟨h.1,h.2.2⟩
theorem rightIn {l : Bag} (h : Right l) : InR (reflect l) :=
  ⟨flipBase h.1,h.2.1,h.2.2.elim (fun e => .inl e) (fun e => .inr (.inr e))⟩
theorem clearOut {l : Bag} (h : Clear l) : OutR (reflect l) :=
  ⟨flipBase ⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2.2⟩

theorem rightR (l : Bag) (h : Middle l) : Right (moveR l) :=
  let t := sideOut l (midIn h)
  ⟨t.1,h.2.1.2,t.2⟩

theorem midR (l : Bag) (h : Right l) : Middle (undoR l) :=
  let t := sideIn l (rightOut h)
  ⟨t.1,⟨t.2.1,h.2.1⟩,t.2.2⟩

theorem clearL (l : Bag) (h : Right l) : Clear (moveL l) := by
  have t := sideOut _ (rightIn h)
  have b := flipBase t.1
  exact ⟨b.1,b.2.1,b.2.2,h.2.2.reduce _,t.2⟩

theorem rightL (l : Bag) (h : Clear l) : Right (undoL l) := by
  have t := sideIn _ (clearOut h)
  have v : l.v ≠ 0 → min l.f l.c = 0 :=
    fun e => (show Free l.f l.c from .inl (Free.left h.2.2.1 e)).minEq
  exact ⟨flipBase t.1,t.2.1,Free.inc h.2.2.2.1 v⟩

theorem undoMoveL (l : Bag) (h : Right l) : undoL (moveL l) = l :=
  congrArg reflect (sideLeftInv _ (rightIn h))

theorem moveUndoL (l : Bag) (h : Clear l) : moveL (undoL l) = l :=
  congrArg reflect (sideRightInv _ (clearOut h))

#print axioms clearL
#print axioms rightL
#print axioms undoMoveL
#print axioms moveUndoL
end WidthFour
