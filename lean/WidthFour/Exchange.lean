import WidthFour.Sides
namespace WidthFour

theorem encodeClear (s : Box) : Clear (encode s) :=
  clearL _ (rightR _ (mid4 _ (initStage (cut s))))

theorem decodeGood (l : Bag) : Good (decode l) := goodJoin _

theorem decodeEncode (s : Box) (h : Good s) : decode (encode s) = s := by
  have i := initStage (cut s)
  have m := mid4 _ i
  have r := rightR _ m
  unfold decode encode
  rw [undoMoveL _ r,sideLeftInv _ (midIn m),undoMove4 _ i,readStage,joinCut s h]

theorem encodeDecode (l : Bag) (h : Clear l) : encode (decode l) = l := by
  have r := rightL _ h
  have m := midR _ r
  have i := init4 _ m
  unfold encode decode
  rw [cutJoin,stageRead _ i,moveUndo4 _ m,sideRightInv _ (rightOut r),moveUndoL l h]

theorem encodeWeight (s : Box) (h : Good s) : Weighs (encode s) s := by
  have w := stageWeight (cut s)
  rw [joinCut s h] at w
  exact (weightL _).transfer ((weightR _).transfer ((weight4 _).transfer w))

theorem decodeWeight (l : Bag) (h : Clear l) : Weighs l (decode l) := by
  have w := encodeWeight _ (decodeGood l)
  rw [encodeDecode l h] at w
  exact w

theorem exchangeGood (s : Box) : Good (exchange s) := decodeGood _

theorem exchangeInvolution (s : Box) (h : Good s) : exchange (exchange s) = s := by
  unfold exchange
  rw [encodeDecode _ (reflectClear _ (encodeClear s)),reflectTwice,decodeEncode _ h]

theorem exchangeStats (s : Box) (h : Good s) :
    (exchange s).h = s.h ∧ skip (exchange s) = mingarc s ∧ mingarc (exchange s) = skip s := by
  have a := encodeWeight _ h
  have b := decodeWeight _ (reflectClear _ (encodeClear s))
  exact ⟨b.1.symm.trans ((congrArg Nat.succ (reflectMass _)).trans a.1),
      b.2.1.symm.trans a.2.2, b.2.2.symm.trans a.2.1⟩

theorem subEq {A : Type} {p : A → Prop} {x y : Subtype p} (e : x.val = y.val) : x = y := by
  cases x; cases y; cases e; rfl

def mirror {n : Nat} (l : Pentagon n) : Pentagon n :=
  ⟨reflect l.val,reflectClear _ l.property.1,
    (congrArg (fun x => x+4) (reflectMass l.val)).trans l.property.2⟩

theorem mirrorInvolution {n : Nat} (l : Pentagon n) : mirror (mirror l) = l := rfl

def polyPhi {n : Nat} (s : Poly n) : Pentagon n :=
  ⟨encode s.val, encodeClear _,
    (congrArg (fun x => x+3) (encodeWeight _ s.property.1).1).trans s.property.2⟩

def polyPsi {n : Nat} (l : Pentagon n) : Poly n :=
  ⟨decode l.val, decodeGood _,
    (congrArg (fun x => x+3) (decodeWeight _ l.property.1).1.symm).trans l.property.2⟩

theorem polyLeft {n : Nat} (s : Poly n) : polyPsi (polyPhi s) = s :=
  subEq (decodeEncode _ s.property.1)

theorem polyRight {n : Nat} (l : Pentagon n) : polyPhi (polyPsi l) = l :=
  subEq (encodeDecode _ l.property.1)

def polyTau {n : Nat} (s : Poly n) := polyPsi (mirror (polyPhi s))

theorem polyInvolution {n : Nat} (s : Poly n) : polyTau (polyTau s) = s :=
  by unfold polyTau; rw [polyRight,mirrorInvolution,polyLeft]

#print axioms decodeEncode
#print axioms encodeDecode
#print axioms encodeWeight
#print axioms exchangeInvolution
#print axioms exchangeStats
#print axioms polyInvolution
end WidthFour
