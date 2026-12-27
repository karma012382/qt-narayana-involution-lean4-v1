import Narayana.Charge
import NaturalArithmetic

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def IsWord : List Bool → Nat → Nat → Prop
  | [], u, h => u = 0 ∧ h = 0
  | true::w, u, h => ∃ u', u = u'+1 ∧ IsWord w u' (h+1)
  | false::w, u, h => ∃ h', h = h'+1 ∧ IsWord w u h'

def words : Nat → Nat → Nat → List (List Bool)
  | 0, _, _ => [[]]
  | n+1, u, h =>
    (Nat.casesOn u [] (fun u' => (words n u' (h+1)).map (List.cons true))) ++
    (Nat.casesOn h [] (fun h' => (words n u h').map (List.cons false)))

theorem wordsMem (n : Nat) (w : List Bool) (u h : Nat) (e : n = u + u + h) :
    w ∈ words n u h ↔ IsWord w u h := by
  induction n generalizing w u h with
  | zero =>
    have hu : u + u = 0 := Nat.eq_zero_of_add_eq_zero_right e.symm
    have h0 : h = 0 := Nat.eq_zero_of_add_eq_zero_left e.symm
    have u0 : u = 0 := Nat.eq_zero_of_add_eq_zero_right hu
    cases h0; cases u0
    constructor
    · intro m; rw [msing (show w ∈ [[]] from m)]; exact ⟨rfl,rfl⟩
    · intro m
      cases w with
      | nil => exact .head _
      | cons b w =>
        cases b with
        | true => obtain ⟨_,t,_⟩ := m; exact (nz _ t.symm).elim
        | false => obtain ⟨_,t,_⟩ := m; exact (nz _ t.symm).elim
  | succ n ih =>
    have eX : ∀ u', u = u'+1 → n = u' + u' + (h+1) := by
      intro u' t; cases t
      exact Nat.succ.inj (e.trans (by nring [u',h] : u'+1+(u'+1)+h = u'+u'+(h+1)+1))
    have eP : ∀ h', h = h'+1 → n = u + u + h' := by
      intro h' t; cases t; exact Nat.succ.inj e
    change w ∈ (Nat.casesOn u [] (fun u' => (words n u' (h+1)).map (List.cons true)) : List (List Bool)) ++
      (Nat.casesOn h [] (fun h' => (words n u h').map (List.cons false))) ↔ _
    constructor
    · intro m
      cases mcat.mp m with
      | inl m =>
        cases u with
        | zero => cases m
        | succ u' =>
          obtain ⟨v,mv,t⟩ := memMap.mp m
          cases t
          exact ⟨u',rfl,(ih v u' (h+1) (eX u' rfl)).mp mv⟩
      | inr m =>
        cases h with
        | zero => cases m
        | succ h' =>
          obtain ⟨v,mv,t⟩ := memMap.mp m
          cases t
          exact ⟨h',rfl,(ih v u h' (eP h' rfl)).mp mv⟩
    · intro m
      cases w with
      | nil =>
        obtain ⟨a,b⟩ := m
        cases a; cases b; cases e
      | cons b w =>
        cases b with
        | true =>
          obtain ⟨u',t,k⟩ := m
          cases t
          exact mcat.mpr (.inl (memMap.mpr ⟨w,(ih w u' (h+1) (eX u' rfl)).mpr k,rfl⟩))
        | false =>
          obtain ⟨h',t,k⟩ := m
          cases t
          exact mcat.mpr (.inr (memMap.mpr ⟨w,(ih w u h' (eP h' rfl)).mpr k,rfl⟩))

theorem wordsUnique (n u h : Nat) : Unique (words n u h) := by
  induction n generalizing u h with
  | zero => exact .cons (fun e => by cases e) .nil
  | succ n ih =>
    change Unique ((Nat.casesOn u [] (fun u' => (words n u' (h+1)).map (List.cons true)) : List (List Bool)) ++
      (Nat.casesOn h [] (fun h' => (words n u h').map (List.cons false))))
    apply ucat
    · cases u with
      | zero => exact .nil
      | succ u' => exact mapUnique (ih _ _) _ (fun _ _ _ _ e => (List.cons.inj e).2)
    · cases h with
      | zero => exact .nil
      | succ h' => exact mapUnique (ih _ _) _ (fun _ _ _ _ e => (List.cons.inj e).2)
    · intro x a b
      cases u with
      | zero => cases a
      | succ u' =>
        cases h with
        | zero => cases b
        | succ h' =>
          obtain ⟨_,_,p⟩ := memMap.mp a
          obtain ⟨_,_,q⟩ := memMap.mp b
          rw [← p] at q
          cases (List.cons.inj q).1

theorem wordLen (w : List Bool) (u h : Nat) (d : IsWord w u h) : w.length = u + u + h := by
  induction w generalizing u h with
  | nil => obtain ⟨a,b⟩ := d; cases a; cases b; rfl
  | cons b w ih =>
    cases b with
    | true =>
      obtain ⟨u',t,k⟩ := d
      cases t
      rw [List.length_cons,ih _ _ k]
      exact (by nring [u',h] : u'+u'+(h+1)+1 = u'+1+(u'+1)+h)
    | false =>
      obtain ⟨h',t,k⟩ := d
      cases t
      rw [List.length_cons,ih _ _ k]; rfl

def dirsOf : List Bool → Nat → Nat → Nat → List (Nat × Nat)
  | [], h, l, _ => [(h,l)]
  | true::w, h, l, c => (h,l) :: dirsOf w (h+1) l c
  | false::w, h, l, 0 => (h,l) :: dirsOf w (h-1) (l+1) (h-1)
  | false::w, h, l, c+1 => (h,l) :: dirsOf w (h-1) l c

def riseW (last : Bool) (h l : Nat) : Wt := if last then ⟨0,0,l⟩ else ⟨1,h,l+l⟩
def baseOf : List Bool → Bool → Nat → Nat → Nat → Wt
  | [], _, _, _, _ => zeroW
  | true::w, last, h, l, c => add (riseW last h l) (baseOf w true (h+1) l c)
  | false::w, _, h, l, 0 => baseOf w false (h-1) (l+1) (h-1)
  | false::w, _, h, l, c+1 => baseOf w false (h-1) l c

def mult (r i j : Nat) : Nat :=
  if i = 0 then 1 else if j = 0 then 1 else 1 + min (max i j) (r - i - j)
abbrev Cell := Nat × Nat × Nat
def cells (r : Nat) : List Cell :=
  bindL (seq (r+1)) fun i => bindL (seq (r+1-i)) fun j => (seq (mult r i j)).map fun c => (i,j,c)
def count (x : Nat × Nat) (xs : List (Nat × Nat)) : Nat :=
  xs.foldr (fun y n => if x = y then n+1 else n) 0

def tagged : List (Nat × Nat) → List (Nat × Nat) → List Cell
  | _, [] => []
  | seen, x::xs => (x.1,x.2,count x seen) :: tagged (x::seen) xs

def insideOf (r : Nat) (w : List Bool) : List Nat :=
  (tagged [] (dirsOf w 0 0 0)).map (fun t => rank t (cells r))
def mkLine (r : Nat) (w : List Bool) : Line :=
  let is := insideOf r w
  ⟨w,baseOf w true 0 0 0,is,sift (fun j => !has j is) (seq (cells r).length)⟩
def swapCell (t : Cell) : Cell := (t.2.1,t.1,t.2.2)

def tableFor (r : Nat) : Table :=
  ⟨(cells r).map (fun t => (t.1,t.2.1)), (cells r).map (fun t => rank (swapCell t) (cells r)),
   (words (r+r) r 0).map (mkLine r)⟩

theorem multSwap (r i j : Nat) : mult r i j = mult r j i := by
  unfold mult
  by_cases a : i = 0
  · rw [ite_eq_left a]
    by_cases b : j = 0
    · rw [ite_eq_left b]
    · rw [ite_eq_right b,ite_eq_left a]
  · rw [ite_eq_right a]
    by_cases b : j = 0
    · rw [ite_eq_left b,ite_eq_left b]
    · rw [ite_eq_right b,ite_eq_right b,ite_eq_right a,maxC i j,subC]
where
  maxC (i j : Nat) : max i j = max j i := by
    rw [Nat.max_def,Nat.max_def]
    by_cases h : i ≤ j
    · rw [ite_eq_left h]
      by_cases k : j ≤ i
      · rw [ite_eq_left k]; exact Nat.le_antisymm k h
      · rw [ite_eq_right k]
    · rw [ite_eq_right h,ite_eq_left (Nat.le_of_lt (Nat.lt_of_not_le h))]
  subC : r - i - j = r - j - i := by
    rw [subs r i j,subs r j i,Nat.add_comm]
  subs (a b c : Nat) : a - b - c = a - (b + c) := by
    induction c with
    | zero => rfl
    | succ c ih => exact congrArg Nat.pred ih

theorem cellMem {r : Nat} {t : Cell} :
    t ∈ cells r ↔ t.1 + t.2.1 ≤ r ∧ t.2.2 < mult r t.1 t.2.1 := by
  obtain ⟨i,j,c⟩ := t
  dsimp only
  constructor
  · intro m
    obtain ⟨a,ha,m⟩ := mbind.mp m
    obtain ⟨b,hb,m⟩ := mbind.mp m
    obtain ⟨d,hd,e⟩ := memMap.mp m
    cases e
    refine ⟨?_,inSeq.mp hd⟩
    have h1 := Nat.le_of_lt_succ (inSeq.mp ha)
    obtain ⟨k,hk⟩ := Nat.le.dest h1
    have h2 := inSeq.mp hb
    rw [← hk,Nat.add_assoc,WidthFour.drop] at h2
    rw [← hk]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ h2) _
  · rintro ⟨h,k⟩
    refine mbind.mpr ⟨i,inSeq.mpr (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) h)),
      mbind.mpr ⟨j,inSeq.mpr ?_,memMap.mpr ⟨c,inSeq.mpr k,rfl⟩⟩⟩
    obtain ⟨d,hd⟩ := Nat.le.dest h
    rw [← hd,Nat.add_assoc,Nat.add_assoc,WidthFour.drop]
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

theorem cellsUnique (r : Nat) : Unique (cells r) := by
  apply ubind (seqUnique _)
  · intro i
    apply ubind (seqUnique _)
    · intro j
      exact mapUnique (seqUnique _) _ (fun a b _ _ e => congrArg (fun t : Cell => t.2.2) e)
    · intro a b t ha hb
      obtain ⟨_,_,p⟩ := memMap.mp ha
      obtain ⟨_,_,q⟩ := memMap.mp hb
      exact congrArg (fun t : Cell => t.2.1) (p.trans q.symm)
  · intro a b t ha hb
    obtain ⟨_,_,ha⟩ := mbind.mp ha
    obtain ⟨_,_,hb⟩ := mbind.mp hb
    obtain ⟨_,_,p⟩ := memMap.mp ha
    obtain ⟨_,_,q⟩ := memMap.mp hb
    exact congrArg (fun t : Cell => t.1) (p.trans q.symm)

theorem swapIn {r : Nat} {t : Cell} (h : t ∈ cells r) : swapCell t ∈ cells r := by
  obtain ⟨a,b⟩ := cellMem.mp h
  refine cellMem.mpr ⟨?_,?_⟩
  · change t.2.1 + t.1 ≤ r
    rw [Nat.add_comm]; exact a
  · change t.2.2 < mult r t.2.1 t.1
    rw [multSwap]; exact b

def cz : Cell := (0,0,0)
theorem sizeFor (r : Nat) : (tableFor r).size = (cells r).length := mapLength _ _
theorem slotFor {r j : Nat} (h : j < (cells r).length) :
    (tableFor r).slot j = ⟨1,(pick cz (cells r) j).1,(pick cz (cells r) j).2.1⟩ := by
  have e : pick (0,0) (tableFor r).dirs j = _ :=
    pickMap cz (0,0) (fun t : Cell => (t.1,t.2.1)) (cells r) h
  rw [Table.slot,e]
theorem mirFor {r j : Nat} (h : j < (cells r).length) :
    (tableFor r).mir j = rank (swapCell (pick cz (cells r) j)) (cells r) :=
  readMap cz _ _ h

theorem validFor (r : Nat) : Valid (tableFor r) where
  mirLt j h := by
    rw [sizeFor] at h ⊢
    rw [mirFor h]
    exact (rankPick cz (swapIn (pickRank cz (cellsUnique r) j h).1)).1
  mirMir j h := by
    rw [sizeFor] at h
    have p := pickRank cz (cellsUnique r) j h
    have q := rankPick cz (swapIn p.1)
    rw [mirFor h,mirFor q.1,q.2]
    exact p.2
  mirSlot j h := by
    rw [sizeFor] at h
    have p := pickRank cz (cellsUnique r) j h
    have q := rankPick cz (swapIn p.1)
    rw [mirFor h,slotFor q.1,q.2,slotFor h]
    rfl
  linesU := mapUnique (wordsUnique _ _ _) _ (fun _ _ _ _ e => congrArg Line.word e)
  extraU q h := by
    obtain ⟨w,_,e⟩ := memMap.mp h
    rw [← e]
    exact siftUnique _ (seqUnique _)
  extraLt q h j m := by
    obtain ⟨w,_,e⟩ := memMap.mp h
    rw [← e] at m
    rw [sizeFor]
    exact inSeq.mp (siftMem.mp m).1

#print axioms wordsMem
#print axioms wordsUnique
#print axioms cellMem
#print axioms cellsUnique
#print axioms validFor
end Narayana
