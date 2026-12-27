import WidthFive.Parts
import WidthFive.Cut
import WidthFive.BackCut
import WidthFive.Stage
import WidthFive.BackStage
import WidthFive.Grid
import WidthFive.BackGrid
import WidthFive.Slide
import WidthFive.BackSlide
import WidthFive.Edge
import WidthFive.BackEdge
import WidthFive.Finish
import WidthFive.BackFinish
import WidthFive.Move1
import WidthFive.BackMove1
import WidthFive.Move2
import WidthFive.BackMove2
import WidthFive.Move3
import WidthFive.BackMove3
namespace WidthFive
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem wtrans {l r s : Bag} (p : Weight l r) (q : Weight r s) : Weight l s :=
  ⟨p.1.trans q.1,p.2.1.trans q.2.1,p.2.2.trans q.2.2⟩

theorem forwardSmall (l : Bag) (h : Tiny l) :
    Tiny3 (simple l) ∧ undoSimple (simple l) = l ∧ Weight (simple l) l := by
  obtain ⟨g,a,wa⟩ := fwdMove1 _ h
  obtain ⟨i,b,wb⟩ := fwdMove2 _ g
  obtain ⟨j,c,wc⟩ := fwdMove3 _ i
  refine ⟨j,?_,wtrans wc (wtrans wb wa)⟩
  unfold undoSimple simple
  rw [c,b,a]

theorem reverseSmall (l : Bag) (h : Tiny3 l) :
    Tiny (undoSimple l) ∧ simple (undoSimple l) = l := by
  obtain ⟨g,a⟩ := revMove3 _ h
  obtain ⟨i,b⟩ := revMove2 _ g
  obtain ⟨j,c⟩ := revMove1 _ i
  refine ⟨j,?_⟩
  unfold undoSimple simple
  rw [c,b,a]

theorem forwardTile (l : Bag) (h : Source l) :
    Target (viaTile l) ∧ undoTile (viaTile l) = l ∧ Weight (viaTile l) l := by
  obtain ⟨g,a,wa⟩ := fwdGrid _ h
  obtain ⟨i,b,wb⟩ := fwdSlide _ g
  obtain ⟨j,c⟩ := revEdge _ i
  have w := (fwdEdge _ j).2.2
  unfold TileWeight at w
  rw [c] at w
  refine ⟨j,?_,w.1.trans (wb.1.trans wa.1.symm),
    w.2.1.trans (wb.2.1.trans wa.2.1.symm),w.2.2.trans (wb.2.2.trans wa.2.2.symm)⟩
  unfold undoTile viaTile
  rw [c,b,a]

theorem reverseTile (l : Bag) (h : Target l) :
    Source (undoTile l) ∧ viaTile (undoTile l) = l := by
  obtain ⟨g,a,_⟩ := fwdEdge _ h
  obtain ⟨i,b⟩ := revSlide _ g
  obtain ⟨j,c⟩ := revGrid _ i
  refine ⟨j,?_⟩
  unfold undoTile viaTile
  rw [c,b,a]

theorem takeL {x y : Nat} (h : x=0 ∨ y=0) (p : 1 ≤ y) : x=0 :=
  h.elim id (fun e => (Nat.not_succ_le_zero 0 (Nat.le_trans p (Nat.le_of_eq e))).elim)
theorem apart {x y : Nat} (h : x=0 ∨ y=0) : x ≤ 0 ∨ y ≤ 0 :=
  h.elim (fun e => .inl (Nat.le_of_eq e)) (fun e => .inr (Nat.le_of_eq e))
theorem zpos (x : Nat) : x=0 ∨ 1 ≤ x := by
  cases x with
  | zero => exact .inl rfl
  | succ x => exact .inr (Nat.succ_le_succ (Nat.zero_le x))

theorem clearCases (l : Bag) (h : Clear l) : Tiny3 l ∨ EndDF l ∨ Tall l := by
  obtain ⟨bc,be,bg,ze,zu,zd,cd,cf,ce,cD,cF,cg,uf,ug,dg⟩ := h
  rcases zpos l.g with hg | hg
  · rcases zpos l.e with he | he
    · rcases zpos (l.d+l.f) with hdf | hdf
      · refine .inl ⟨?_,apart bc,apart (Or.symm zu)⟩
        rw [he,hg,Nat.add_zero,Nat.add_zero,hdf]
      · refine .inr (.inl ⟨?_,hdf,apart (Or.symm zd),apart (Or.symm uf)⟩)
        rcases zpos l.f with hf | hf
        · rw [hf,Nat.add_zero] at hdf
          rw [takeL cd hdf,takeL cD hdf,he,hg]
        · rw [takeL cf hf,takeL cF hf,he,hg]
    · refine .inr (.inr ⟨?_,.inl ⟨?_,he,apart cd,apart cf,apart uf⟩⟩)
      · rw [takeL ce he,takeL be he]
      · rw [hg,takeL ze he]
  · refine .inr (.inr ⟨?_,.inr ⟨?_,hg,apart ze,apart cf⟩⟩)
    · rw [takeL cg hg,takeL bg hg]
    · rw [takeL ug hg,takeL dg hg]

def Next (l : Bag) := Mid l ∨ Tall l
theorem toMiddle (l : Bag) (h : Fixed l ∨ Source l) :
    Next (middle l) ∧ unmiddle (middle l) = l ∧ Weight (middle l) l := by
  unfold middle unmiddle
  rcases h with hf | hs
  · obtain ⟨_,e,p⟩ := fixedCase _ hf
    have k : ¬ 1 ≤ l.e+l.f+l.g := Nat.not_le_of_lt (Nat.succ_le_succ e)
    rw [ite_eq_right k,ite_eq_right k]
    exact ⟨.inl p,rfl,rfl,rfl,rfl⟩
  · obtain ⟨g,a,w⟩ := forwardTile _ hs
    obtain ⟨e,p⟩ := targetCase _ g
    rw [ite_eq_left (sourceCase _ hs).2,ite_eq_left e]
    exact ⟨p,a,w⟩

theorem fromMiddle (l : Bag) (h : Next l) :
    (Fixed (unmiddle l) ∨ Source (unmiddle l)) ∧ middle (unmiddle l) = l := by
  have alt : (Fixed l ∧ l.e+l.f+l.g ≤ 0) ∨ (Target l ∧ 1 ≤ l.e+l.f+l.g) := by
    rcases h with hm | ht
    · exact (midCase _ hm).2
    · exact .inr ⟨.inr ht,(tallCase _ ht).2.2.1⟩
  unfold unmiddle middle
  rcases alt with ⟨hf,e⟩ | ⟨ht,e⟩
  · have k : ¬ 1 ≤ l.e+l.f+l.g := Nat.not_le_of_lt (Nat.succ_le_succ e)
    rw [ite_eq_right k,ite_eq_right k]
    exact ⟨.inl hf,rfl⟩
  · obtain ⟨g,a⟩ := reverseTile _ ht
    rw [ite_eq_left e,ite_eq_left (sourceCase _ g).2]
    exact ⟨.inr g,a⟩

theorem lastForward (l : Bag) (h : Next l) :
    (EndDF (lastMove l) ∨ Tall (lastMove l)) ∧ undoLast (lastMove l) = l ∧
    Weight (lastMove l) l := by
  unfold lastMove undoLast
  rcases h with hm | ht
  · obtain ⟨g,a,w⟩ := fwdFinish _ hm
    rw [ite_eq_left (midCase _ hm).1,ite_eq_left (endCase _ g).2.1]
    exact ⟨.inl g,a,w⟩
  · have k : ¬ l.e+l.g ≤ 0 := Nat.not_le_of_lt (tallCase _ ht).2.1
    rw [ite_eq_right k,ite_eq_right k]
    exact ⟨.inr ht,rfl,rfl,rfl,rfl⟩

theorem lastReverse (l : Bag) (h : EndDF l ∨ Tall l) :
    Next (undoLast l) ∧ lastMove (undoLast l) = l := by
  unfold undoLast lastMove
  rcases h with he | ht
  · obtain ⟨g,a⟩ := revFinish _ he
    rw [ite_eq_left (endCase _ he).2.1,ite_eq_left (midCase _ g).1]
    exact ⟨.inl g,a⟩
  · have k : ¬ l.e+l.g ≤ 0 := Nat.not_le_of_lt (tallCase _ ht).2.1
    rw [ite_eq_right k,ite_eq_right k]
    exact ⟨.inr ht,rfl⟩

theorem rawBig (l : Bag) (h : Fixed l ∨ Source l) : ¬ l.d+l.e+l.f+l.g ≤ 0 :=
  Nat.not_le_of_lt (show 1 ≤ l.d+l.e+l.f+l.g from
    h.elim (fun p => (fixedCase _ p).1) (fun p => (sourceCase _ p).1))
theorem clearBig (l : Bag) (h : EndDF l ∨ Tall l) : (¬ l.d+l.e+l.f+l.g ≤ 0) ∧ Clear l :=
  h.elim (fun p => ⟨Nat.not_le_of_lt (endCase _ p).1,(endCase _ p).2.2⟩)
    (fun p => ⟨Nat.not_le_of_lt (tallCase _ p).1,(tallCase _ p).2.2.2⟩)

theorem straightenOK (l : Bag) (h : Raw l) :
    Clear (straighten l) ∧ undo (straighten l) = l ∧ Weight (straighten l) l := by
  unfold straighten undo
  change Tiny l ∨ Fixed l ∨ Source l at h
  rcases h with ht | hb
  · obtain ⟨g,a,w⟩ := forwardSmall _ ht
    obtain ⟨e,p⟩ := tinyFinal _ g
    rw [ite_eq_left (tinyCase _ ht),ite_eq_left e]
    exact ⟨p,a,w⟩
  · obtain ⟨g,a,w⟩ := toMiddle _ hb
    obtain ⟨i,b,v⟩ := lastForward _ g
    obtain ⟨e,p⟩ := clearBig _ i
    rw [ite_eq_right (rawBig _ hb),ite_eq_right e,b,a]
    exact ⟨p,rfl,wtrans v w⟩

theorem undoOK (l : Bag) (h : Clear l) : Raw (undo l) ∧ straighten (undo l) = l := by
  unfold straighten undo
  rcases clearCases _ h with ht | hb
  · obtain ⟨g,a⟩ := reverseSmall _ ht
    rw [ite_eq_left (tinyFinal _ ht).1,ite_eq_left (tinyCase _ g)]
    exact ⟨.inl g,a⟩
  · obtain ⟨g,a⟩ := lastReverse _ hb
    obtain ⟨i,b⟩ := fromMiddle _ g
    rw [ite_eq_right (clearBig _ hb).1,ite_eq_right (rawBig _ i),b,a]
    exact ⟨.inr i,rfl⟩

#print axioms clearCases
#print axioms straightenOK
#print axioms undoOK
end WidthFive
