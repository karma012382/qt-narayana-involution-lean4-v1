import Narayana.Affine
import Narayana.Chain

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def look : List Nat → Vec → Nat → Nat
  | [], _, _ => 0
  | j::js, g, i => unit j (hd g) i + look js (tl g) i

theorem lookOff {js : List Nat} (g : Vec) {i : Nat} (h : i ∈ js → False) : look js g i = 0 := by
  induction js generalizing g with
  | nil => rfl
  | cons j js ih =>
    change unit j (hd g) i + look js (tl g) i = 0
    rw [unitOff _ (fun e : i = j => h (e ▸ .head _)),ih _ (fun m => h (.tail _ m))]

theorem lookMap {js : List Nat} (u : Unique js) (f : Nat → Nat) {i : Nat} (h : i ∈ js) :
    look js (js.map f) i = f i := by
  induction u with
  | nil => cases h
  | @cons j js n _ ih =>
    change unit j (f j) i + look js (js.map f) i = f i
    by_cases e : i = j
    · cases e; rw [unitOn,lookOff _ n]; rfl
    · rw [unitOff _ e,Nat.zero_add]; exact ih ((mcons h).resolve_left e)

theorem lookRead {js : List Nat} (u : Unique js) (g : Vec) (l : g.length = js.length) :
    js.map (look js g) = g := by
  induction u generalizing g with
  | nil => cases g; rfl; cases l
  | @cons j js n _ ih =>
    cases g with
    | nil => cases l
    | cons a g =>
      change (unit j a j + look js g j) :: js.map (fun i => unit j a i + look js g i) = _
      rw [unitOn,lookOff g n]
      apply congrArg (List.cons a)
      refine Eq.trans (mapEq _ ?_) (ih g (Nat.succ.inj l))
      intro i m
      rw [unitOff _ (fun e : i = j => n (e ▸ m)),Nat.zero_add]

theorem lookValue {T : Table} {js : List Nat} (h : ∀ j, j ∈ js → j < T.size) (g : Vec)
    (ds : List (Nat × Nat)) (e : js.map T.slot = ds.map (fun x => Wt.mk 1 x.1 x.2)) :
    value T (look js g) = flow g ds := by
  induction js generalizing g ds with
  | nil => cases ds with
    | nil => exact valueZero
    | cons d ds => cases e
  | cons j js ih => cases ds with
    | nil => cases e
    | cons d ds =>
      have e1 : T.slot j = ⟨1,d.1,d.2⟩ := (List.cons.inj e).1
      change value T (fun i => unit j (hd g) i + look js (tl g) i) = add _ (flow (tl g) ds)
      rw [valuePlus,valueUnit (h j (.head _)),ih (fun j m => h j (.tail _ m)) _ ds (List.cons.inj e).2,e1]

def encodeW (r m : Nat) (s : Pt) : List Bool × Vec := enc (r+r) true 0 s.xs s.ps (m+1)
def stateOf (r : Nat) (z : List Bool × Vec) : State :=
  let L := mkLine r z.1
  ⟨⟨L,blanks L.extra⟩,tab (tableFor r).size (look L.inside z.2)⟩
def encode (r m : Nat) (s : Pt) : State := stateOf r (encodeW r m s)
def gapsOf (z : State) : Vec := z.x.r.inside.map (readV z.v)
def decode (z : State) : Pt := ⟨outX z.x.r.word true 0 (gapsOf z),outP z.x.r.word true 0 (gapsOf z)⟩

theorem lineIn {r : Nat} {w : List Bool} (dy : IsWord w r 0) : mkLine r w ∈ (tableFor r).lines :=
  memMap.mpr ⟨w,(wordsMem _ w r 0 rfl).mpr dy,rfl⟩
theorem lineOut {r : Nat} {L : Line} (h : L ∈ (tableFor r).lines) :
    IsWord L.word r 0 ∧ L = mkLine r L.word := by
  obtain ⟨w,m,e⟩ := memMap.mp h
  have d := (wordsMem _ w r 0 rfl).mp m
  rw [← e]; exact ⟨d,rfl⟩

theorem quietPlace {r : Nat} (w : List Bool) (g : Vec) :
    quiet (tab (tableFor r).size (look (mkLine r w).inside g)) (mkLine r w).extra = true := by
  apply allTrue
  intro j m
  have k := siftMem.mp m
  have lt : j < (tableFor r).size := by rw [sizeFor]; exact inSeq.mp k.1
  apply decide_eq_true
  rw [tabRead _ _ lt]
  apply lookOff
  intro q
  have b := k.2
  rw [show has j (insideOf r w) = true from hasMem.mpr q] at b
  cases b

theorem stateOK {r : Nat} {w : List Bool} (dy : IsWord w r 0) (g : Vec) :
    OK (tableFor r) (stateOf r (w,g)) ∧ rest (stateOf r (w,g)) = true := by
  refine ⟨⟨⟨lineIn dy,mapLength _ _⟩,tabFull _ _,?_⟩,quietPlace w g⟩
  intro j _
  change mark (mkLine r w).extra (blanks (mkLine r w).extra) j ≤ _
  rw [zeroMarks]; exact Nat.zero_le _

theorem stateScore {r : Nat} {w : List Bool} (dy : IsWord w r 0) (g : Vec) :
    score (tableFor r) (stateOf r (w,g)) = rem w true 0 0 0 g := by
  have e : weight (tableFor r) (tab (tableFor r).size (look (insideOf r w) g)) =
      flow g (dirsOf w 0 0 0) := by
    rw [weightTab]
    exact lookValue (fun j m => by rw [sizeFor]; exact insideLt dy j m) g _ (insideSlots dy)
  exact congrArg (add (baseOf w true 0 0 0)) e

theorem stateGaps {r : Nat} {w : List Bool} (dy : IsWord w r 0) (g : Vec)
    (l : g.length = w.length+1) : gapsOf (stateOf r (w,g)) = g := by
  refine Eq.trans (mapEq (insideOf r w) (g := look (insideOf r w) g)
    (fun i m => tabRead _ _ (by rw [sizeFor]; exact insideLt dy i m))) ?_
  apply lookRead (insideUnique dy)
  rw [l,insideLen dy,wordLen w r 0 dy]

theorem stateBack {r : Nat} {z : State} (h : OK (tableFor r) z) (q : rest z = true) :
    stateOf r (z.x.r.word,gapsOf z) = z := by
  obtain ⟨dy,e⟩ := lineOut h.1.1
  have b := atRest (validFor r) h q
  have v : tab (tableFor r).size (look (mkLine r z.x.r.word).inside (gapsOf z)) = z.v := by
    refine Eq.trans (tabEq ?_) (readTab _ z.v h.2.1)
    intro i lt
    have iU : Unique z.x.r.inside := by rw [e]; exact insideUnique dy
    rw [← e]
    rcases memOr i z.x.r.inside with m | m
    · exact lookMap iU (readV z.v) m
    · rw [lookOff _ m]
      have ex : i ∈ z.x.r.extra := by
        rw [e]
        refine siftMem.mpr ⟨inSeq.mpr (by rw [← sizeFor]; exact lt),?_⟩
        rw [e] at m
        cases p : has i (insideOf r z.x.r.word) with
        | false => rfl
        | true => exact (m (hasMem.mp p)).elim
      exact (of_decide_eq_true (eAll q ex)).symm
  unfold stateOf
  dsimp only
  rw [v,← e,← b]

theorem encodeFacts {r m : Nat} {s : Pt} (h : Good r m s) :
    OK (tableFor r) (encode r m s) ∧ rest (encode r m s) = true ∧
    decode (encode r m s) = s ∧ score (tableFor r) (encode r m s) = ⟨m,skip s,mingarc m s⟩ := by
  obtain ⟨lx,lp,a,b,d⟩ := h
  have k : Merged (encodeW r m s) true 0 s.xs.length 0 s.xs s.ps (m+1) :=
    encOK (r+r) true 0 0 s.xs s.ps (m+1) (by rw [lx,lp]) a (by
      cases s with | mk xs ps =>
      cases ps with
      | nil => exact Nat.succ_le_succ (Nat.zero_le _)
      | cons p ps =>
        refine ⟨?_,b.2⟩
        cases xs with
        | nil => cases d
        | cons x xs => exact Nat.lt_of_le_of_lt (Nat.zero_le _) d.1) d
  rw [lx] at k
  obtain ⟨dy,len,ex,ep,eh⟩ := k
  have o := stateOK dy (encodeW r m s).2
  have g := stateGaps dy _ len
  refine ⟨o.1,o.2,?_,?_⟩
  · change Pt.mk (outX _ true 0 (gapsOf (encode r m s))) (outP _ true 0 (gapsOf (encode r m s))) = s
    rw [show gapsOf (encode r m s) = (encodeW r m s).2 from g]
    change Pt.mk (outX (encodeW r m s).1 true 0 _) (outP (encodeW r m s).1 true 0 _) = s
    rw [ex,ep]
  · refine (stateScore dy (encodeW r m s).2).trans ?_
    have w := weightsAffine (encodeW r m s).2 dy
    dsimp only at w
    rw [ex,ep,eh] at w
    have t := Nat.succ.inj w.1
    rw [← t] at w
    exact wEq t.symm w.2.1.symm w.2.2.symm

theorem decodeFacts {r : Nat} {z : State} (h : OK (tableFor r) z) (q : rest z = true) :
    let m := (score (tableFor r) z).d
    Good r m (decode z) ∧ encode r m (decode z) = z ∧
    skip (decode z) = (score (tableFor r) z).a ∧ mingarc m (decode z) = (score (tableFor r) z).b := by
  obtain ⟨dy,e⟩ := lineOut h.1.1
  have sb := stateBack h q
  have len : (gapsOf z).length = z.x.r.word.length+1 := by
    unfold gapsOf
    rw [mapLength,wordLen _ r 0 dy]
    rw [e]; exact insideLen dy
  have sc := stateScore dy (gapsOf z)
  rw [sb] at sc
  have w := weightsAffine (gapsOf z) dy
  have og := outGood z.x.r.word true 0 r 0 (gapsOf z) dy
  have eo := encOut z.x.r.word true 0 r 0 (gapsOf z) dy len
  dsimp only at w
  rw [← sc] at w
  dsimp only
  have ul := underLen og.2.2.2
  refine ⟨⟨og.1,ul.trans og.1,og.2.1,?_,og.2.2.2⟩,?_,w.2.1,w.2.2⟩
  · have c := climbLe (Nat.zero_le _) og.2.2.1
    rw [w.1] at c
    exact c
  · unfold encode encodeW
    change stateOf r (enc (r+r) true 0 (outX _ true 0 (gapsOf z)) (outP _ true 0 (gapsOf z)) _) = z
    rw [← w.1]
    have n : z.x.r.word.length = r+r := wordLen _ r 0 dy
    rw [n] at eo
    rw [eo,sb]

def tau (r m : Nat) (s : Pt) : Pt := decode (visit (tableFor r) (encode r m s))

theorem point_result (r : Nat) (hb : Balanced (tableFor r)) (m : Nat) {s : Pt} (h : Good r m s) :
    Good r m (tau r m s) ∧ tau r m (tau r m s) = s ∧
    skip (tau r m s) = mingarc m s ∧ mingarc m (tau r m s) = skip s := by
  obtain ⟨ok,q,back,sc⟩ := encodeFacts h
  obtain ⟨ok',q',inv,sw⟩ := firstReturn (validFor r) hb ok q
  have d := decodeFacts ok' q'
  dsimp only at d
  rw [sw,sc] at d
  refine ⟨d.1,?_,d.2.2.1,d.2.2.2⟩
  have e : encode r m (tau r m s) = visit (tableFor r) (encode r m s) := d.2.1
  change decode (visit (tableFor r) (encode r m (tau r m s))) = s
  rw [e,inv,back]

#print axioms encodeFacts
#print axioms decodeFacts
#print axioms point_result
end Narayana
