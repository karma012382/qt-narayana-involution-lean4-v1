import Narayana.Counting

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def Symmetric (r : Nat) : Prop := ∀ m a b, coeff r m a b = coeff r m b a

section sums
variable {A B : Type}

theorem transferW [DecidableEq B] {xs : List A} {ys : List B} (ux : Unique xs) (uy : Unique ys)
    (P : A → Bool) (Q : B → Bool) (F : A → B) (G : B → A) (f : A → Nat) (g : B → Nat)
    (hF : ∀ x, x ∈ xs → P x = true → F x ∈ ys ∧ Q (F x) = true ∧ G (F x) = x)
    (hG : ∀ y, y ∈ ys → Q y = true → G y ∈ xs ∧ P (G y) = true ∧ F (G y) = y)
    (e : ∀ x, x ∈ xs → P x = true → f x = g (F x)) :
    total xs (fun x => if P x then f x else 0) = total ys (fun y => if Q y then g y else 0) := by
  let mat := fun x y => if P x then (if F x = y then g y else 0) else 0
  calc
    total xs (fun x => if P x then f x else 0) = total xs (fun x => total ys (mat x)) := by
      apply totEq
      intro x hx
      by_cases p : P x = true
      · rw [ite_eq_left p]
        have a := focus uy (hF x hx p).1 (mat x) (fun y _ h => by
          change (if P x then (if F x = y then g y else 0) else 0) = 0
          rw [ite_eq_left p]; exact ite_eq_right (Ne.symm h))
        refine (a.trans ?_).symm
        change (if P x then (if F x = F x then g (F x) else 0) else 0) = f x
        rw [ite_eq_left p,ite_eq_left rfl,e x hx p]
      · rw [ite_eq_right p]
        exact (totOff (fun y _ => ite_eq_right p)).symm
    _ = total ys (fun y => total xs (fun x => mat x y)) :=
      (totalBuilt xs).commute (totalBuilt ys) mat
    _ = total ys (fun y => if Q y then g y else 0) := by
      apply totEq
      intro y hy
      by_cases q : Q y = true
      · rw [ite_eq_left q]
        obtain ⟨gx,gp,gf⟩ := hG y hy q
        have a := focus ux gx (fun x => mat x y) (fun x hx h => by
          change (if P x then (if F x = y then g y else 0) else 0) = 0
          by_cases p : P x = true
          · rw [ite_eq_left p]
            exact ite_eq_right (fun t : F x = y => h ((hF x hx p).2.2.symm.trans (congrArg G t)))
          · exact ite_eq_right p)
        refine a.trans ?_
        change (if P (G y) then (if F (G y) = y then g y else 0) else 0) = g y
        rw [ite_eq_left gp,ite_eq_left gf]
      · rw [ite_eq_right q]
        apply totOff
        intro x hx
        by_cases p : P x = true
        · change (if P x then (if F x = y then g y else 0) else 0) = 0
          rw [ite_eq_left p]
          exact ite_eq_right (fun t : F x = y => q (t ▸ (hF x hx p).2.1))
        · exact ite_eq_right p

theorem transfer [DecidableEq B] {xs : List A} {ys : List B} (ux : Unique xs) (uy : Unique ys)
    (P : A → Bool) (Q : B → Bool) (F : A → B) (G : B → A)
    (hF : ∀ x, x ∈ xs → P x = true → F x ∈ ys ∧ Q (F x) = true ∧ G (F x) = x)
    (hG : ∀ y, y ∈ ys → Q y = true → G y ∈ xs ∧ P (G y) = true ∧ F (G y) = y) :
    total xs (fun x => if P x then 1 else 0) = total ys (fun y => if Q y then 1 else 0) :=
  transferW ux uy P Q F G (fun _ => 1) (fun _ => 1) hF hG (fun _ _ _ => rfl)

def nub [DecidableEq A] (xs : List A) : List A :=
  xs.foldr (fun x ys => if has x ys then ys else x::ys) []
theorem nubMem [DecidableEq A] {xs : List A} {x : A} (h : x ∈ xs) : x ∈ nub xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    change x ∈ (if has y (nub ys) then nub ys else y::nub ys)
    by_cases e : has y (nub ys) = true
    · rw [ite_eq_left e]
      cases mcons h with
      | inl t => cases t; exact hasMem.mp e
      | inr t => exact ih t
    · rw [ite_eq_right e]
      cases mcons h with
      | inl t => cases t; exact .head _
      | inr t => exact .tail _ (ih t)
theorem nubUnique [DecidableEq A] (xs : List A) : Unique (nub xs) := by
  induction xs with
  | nil => exact .nil
  | cons y ys ih =>
    change Unique (if has y (nub ys) then nub ys else y::nub ys)
    by_cases e : has y (nub ys) = true
    · rw [ite_eq_left e]; exact ih
    · rw [ite_eq_right e]; exact .cons (fun m => e (hasMem.mpr m)) ih

theorem grouped [DecidableEq B] (xs : List A) (K : A → B) (U : List B) (u : Unique U)
    (h : ∀ x, x ∈ xs → K x ∈ U) (f : B → Nat) :
    total xs (fun x => f (K x)) =
    total U (fun k => f k * total xs (fun x => if K x = k then 1 else 0)) := by
  have e : ∀ k, k ∈ U → f k * total xs (fun x => if K x = k then 1 else 0) =
      total xs (fun x => if K x = k then f k else 0) := by
    intro k _
    rw [← totScale]
    apply totEq
    intro x _
    by_cases t : K x = k
    · rw [ite_eq_left t,ite_eq_left t,Nat.mul_one]
    · rw [ite_eq_right t,ite_eq_right t,Nat.mul_zero]
  rw [totEq U e,(totalBuilt U).commute (totalBuilt xs) (fun k x => if K x = k then f k else 0)]
  apply totEq
  intro x hx
  exact ((focus u (h x hx) (fun k => if K x = k then f k else 0)
    (fun k _ t => ite_eq_right (Ne.symm t))).trans (ite_eq_left rfl)).symm

theorem regroup [DecidableEq B] (xs : List A) (K L : A → B)
    (f : B → Nat)
    (h : ∀ k, f k * total xs (fun x => if K x = k then 1 else 0) =
      f k * total xs (fun x => if L x = k then 1 else 0)) : total xs (fun x => f (K x)) = total xs (fun x => f (L x)) := by
  have keyFirst : ∀ x, x ∈ xs → K x ∈ nub (xs.map K ++ xs.map L) := fun x hx =>
    nubMem (mcat.mpr (.inl (memMap.mpr ⟨x,hx,rfl⟩)))
  have l1 : ∀ x, x ∈ xs → L x ∈ nub (xs.map K ++ xs.map L) := fun x hx =>
    nubMem (mcat.mpr (.inr (memMap.mpr ⟨x,hx,rfl⟩)))
  rw [grouped xs K _ (nubUnique _) keyFirst f,grouped xs L _ (nubUnique _) l1 f]
  exact totEq _ (fun k _ => h k)

theorem splitCount (xs : List A) (P R : A → Bool) :
    total xs (fun x => if P x then 1 else 0) =
    total xs (fun x => if P x && R x then 1 else 0) + total xs (fun x => if P x && !R x then 1 else 0) := by
  rw [← totPlus]
  apply totEq
  intro x _
  cases P x <;> cases R x <;> rfl

theorem lastTerm (n : Nat) (f : Nat → Nat) : total (seq (n+1)) f = total (seq n) f + f n := by
  induction n generalizing f with
  | zero => change f 0 + 0 = 0 + f 0; rw [Nat.zero_add,Nat.add_zero]
  | succ n ih =>
    change f 0 + total ((seq (n+1)).map Nat.succ) f = f 0 + total ((seq n).map Nat.succ) f + f (n+1)
    rw [totMap,totMap,ih,Nat.add_assoc]

end sums

section free
variable {T : Table}

def close (T : Table) (w : State) : State := ⟨w.x,reserve T w.x w.v⟩
def openS (T : Table) (z : State) : State := ⟨z.x,free T z.x z.v⟩

def tint (T : Table) (w : State) : Wt := color T (close T w)

theorem closeOK {w : State} (l : Legal T w.x) : OK T (close T w) :=
  ⟨l,tabFull _ _,assigned _ _⟩
theorem openClose {w : State} (h : Full T w.v) : openS T (close T w) = w := by
  cases w; exact congrArg (State.mk _) (released _ h)
theorem closeOpen {z : State} (h : OK T z) : close T (openS T z) = z := by
  cases z; exact congrArg (State.mk _) (reserved h.2.1 h.2.2)

theorem closeScore (hT : Valid T) {w : State} (l : Legal T w.x) :
    score T (close T w) = add (raw T w.x) (weight T w.v) := by
  change add _ (weight T (reserve T w.x w.v)) = _
  rw [reserveW hT l,← plusA]; rfl
theorem closeTint (hT : Valid T) {w : State} (l : Legal T w.x) :
    tint T w = add (label T w.x) (turn (odd w.x.bits) (weight T w.v)) := by
  change turn (odd w.x.bits) (score T (close T w)) = _
  rw [closeScore hT l,turn_add]; rfl

theorem turnD (p : Bool) (k : Wt) : (turn p k).d = k.d := by cases p <;> rfl
theorem colorD (z : State) : (color T z).d = (score T z).d := turnD _ _

theorem poolIn {w : State} {m : Nat} (l : Legal T w.x) (f : Full T w.v)
    (h : (weight T w.v).d ≤ m) : w ∈ pool T m := by
  refine mbind.mpr ⟨w.x,inAtoms.mpr l,memMap.mpr ⟨w.v,?_,rfl⟩⟩
  have f' : w.v.length = T.size := f
  rw [← f']
  apply vectorsIn
  intro j hj
  rw [f'] at hj
  exact Nat.le_trans (contained (ixIn.mpr hj) (readV w.v)) h

theorem vecFull {k m : Nat} {v : Vec} (h : v ∈ vectors k m) :
    v.length = k ∧ ∀ j, j < k → readV v j ≤ m := by
  induction k generalizing v with
  | zero => cases msing h; exact ⟨rfl,fun _ l => (Nat.not_succ_le_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨a,ha,q⟩ := mbind.mp (show v ∈ bindL (seq (m+1)) (fun a => (vectors k m).map (List.cons a)) from h)
    obtain ⟨u,hu,e⟩ := memMap.mp q
    cases e
    have r := ih hu
    refine ⟨congrArg Nat.succ r.1,?_⟩
    intro j l
    cases j with
    | zero => exact Nat.le_of_lt_succ (inSeq.mp ha)
    | succ j => exact r.2 j (Nat.le_of_succ_le_succ l)

theorem poolOut {w : State} {m : Nat} (h : w ∈ pool T m) : Legal T w.x ∧ Full T w.v := by
  obtain ⟨x,hx,q⟩ := mbind.mp h
  obtain ⟨v,hv,e⟩ := memMap.mp q
  cases e
  exact ⟨inAtoms.mp hx,(vecFull hv).1⟩

theorem poolUnique (hT : Valid T) (m : Nat) : Unique (pool T m) := by
  apply ubind (atomsUnique hT.linesU)
  · intro x
    exact mapUnique (vectorsUnique _ _) _ (fun _ _ _ _ e => congrArg State.v e)
  · intro a b s ha hb
    obtain ⟨_,_,p⟩ := memMap.mp ha
    obtain ⟨_,_,q⟩ := memMap.mp hb
    exact congrArg State.x (p.trans q.symm)

def flipT (T : Table) (w : State) : State := openS T (tog (close T w))

theorem flipFacts (hT : Valid T) {w : State} (l : Legal T w.x) (f : Full T w.v)
    (r : rest (close T w) = false) :
    Legal T (flipT T w).x ∧ Full T (flipT T w).v ∧ rest (close T (flipT T w)) = false ∧
    tint T (flipT T w) = flip (tint T w) ∧ flipT T (flipT T w) = w ∧
    (weight T (flipT T w).v).d ≤ (tint T w).d := by
  have o := closeOK l
  have t := tog_ok hT o
  have c : close T (flipT T w) = tog (close T w) := closeOpen t
  have col : tint T (flipT T w) = flip (tint T w) := by
    change color T (close T (flipT T w)) = _
    rw [c]; exact tog_color o r
  refine ⟨t.1,tabFull _ _,?_,col,?_,?_⟩
  · rw [c]; exact r
  · change openS T (tog (close T (flipT T w))) = w
    rw [c,tog_tog,openClose f]
  · have e : (tint T (flipT T w)).d = (tint T w).d :=
      (congrArg Wt.d col).trans rfl
    rw [← e]
    change _ ≤ (color T (close T (flipT T w))).d
    rw [colorD,closeScore hT (w := flipT T w) t.1]
    exact Nat.le_add_left _ _

def tints (T : Table) (m : Nat) (k : Wt) : Nat :=
  total (pool T m) (fun w => if decide (tint T w = k) then 1 else 0)

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases h

theorem movingSym (hT : Valid T) (k : Wt) :
    total (pool T k.d) (fun w => if decide (tint T w = k) && !rest (close T w) then 1 else 0) =
    total (pool T k.d) (fun w => if decide (tint T w = flip k) && !rest (close T w) then 1 else 0) := by
  have go : ∀ k' : Wt, k'.d = k.d → ∀ w, w ∈ pool T k.d →
      (decide (tint T w = k') && !rest (close T w)) = true →
      flipT T w ∈ pool T k.d ∧ (decide (tint T (flipT T w) = flip k') && !rest (close T (flipT T w))) = true ∧
      flipT T (flipT T w) = w := by
    intro k' hk w hw p
    have o := poolOut hw
    have pp := both p
    cases r : rest (close T w) with
    | true => rw [r] at pp; cases pp.2
    | false =>
      have e : tint T w = k' := of_decide_eq_true pp.1
      have g := flipFacts hT o.1 o.2 r
      refine ⟨poolIn g.1 g.2.1 (Nat.le_trans g.2.2.2.2.2 (Nat.le_of_eq ((congrArg Wt.d e).trans hk))),?_,g.2.2.2.2.1⟩
      rw [g.2.2.1,g.2.2.2.1,e,decide_eq_true rfl]; rfl
  exact transfer (poolUnique hT _) (poolUnique hT _) _ _ (flipT T) (flipT T)
    (go k rfl) (go (flip k) rfl)

def shifts (T : Table) (m : Nat) (l k : Wt) : Nat :=
  total (vectors T.size m) (fun u => if add k (weight T u) = l then 1 else 0)

theorem reflectIn (hT : Valid T) {m : Nat} {u : Vec} (h : u ∈ vectors T.size m) :
    reflect T u ∈ vectors T.size m ∧ reflect T (reflect T u) = u := by
  have a := vecFull h
  refine ⟨?_,reflect_reflect hT a.1⟩
  have e : (reflect T u).length = T.size := tabFull _ _
  have q : reflect T u ∈ vectors (reflect T u).length m := by
    apply vectorsIn
    intro j hj
    rw [e] at hj
    rw [reflect,tabRead _ _ hj]
    exact a.2 _ (hT.mirLt j hj)
  rw [e] at q
  exact q

theorem flipIff {a b : Wt} (h : a = flip b) : flip a = b := by rw [h]; rfl

theorem shiftsFlip (hT : Valid T) (m : Nat) (l k : Wt) :
    shifts T m (flip l) k = shifts T m l (flip k) := by
  apply reindex (vectorsUnique _ _) (reflect T) (fun u h => reflectIn hT h)
  intro u _
  have e : add (flip k) (weight T (reflect T u)) = flip (add k (weight T u)) := by
    rw [reflectWeight hT]; rfl
  rw [e]
  by_cases t : add k (weight T u) = flip l
  · rw [ite_eq_left t,ite_eq_left (flipIff t)]
  · rw [ite_eq_right t,ite_eq_right (fun q => t (flipIff q.symm).symm)]

theorem tintsSum (hT : Valid T) (m : Nat) (k : Wt) :
    tints T m k = total (atoms T) (fun x => shifts T m k (label T x)) := by
  rw [tints,pool,totBind]
  apply totEq
  intro x hx
  have l := inAtoms.mp hx
  rw [totMap]
  cases o : odd x.bits with
  | false =>
    apply totEq
    intro u _
    have e : tint T ⟨x,u⟩ = add (label T x) (weight T u) := by
      rw [closeTint hT (w := ⟨x,u⟩) l]; dsimp only; rw [o]; rfl
    rw [e]
    by_cases t : add (label T x) (weight T u) = k
    · rw [ite_eq_left t,ite_eq_left (decide_eq_true t)]
    · rw [ite_eq_right t,ite_eq_right (fun q => t (of_decide_eq_true q))]
  | true =>
    apply reindex (vectorsUnique _ _) (reflect T) (fun u h => reflectIn hT h)
    intro u _
    have e : tint T ⟨x,u⟩ = add (label T x) (weight T (reflect T u)) := by
      rw [closeTint hT (w := ⟨x,u⟩) l,reflectWeight hT]; dsimp only; rw [o]; rfl
    rw [e]
    by_cases t : add (label T x) (weight T (reflect T u)) = k
    · rw [ite_eq_left t,ite_eq_left (decide_eq_true t)]
    · rw [ite_eq_right t,ite_eq_right (fun q => t (of_decide_eq_true q))]
end free

theorem restZero {T : Table} (hT : Valid T) {z : State} (h : OK T z) (r : rest z = true) :
    openS T z = ⟨z.x,z.v⟩ := by
  apply congrArg (State.mk z.x)
  refine Eq.trans (tabEq ?_) (readTab T.size z.v h.2.1)
  intro j _
  rw [atRest hT h r,zeroMarks]; rfl

theorem restCount (r : Nat) (k : Wt) :
    total (pool (tableFor r) k.d) (fun w =>
      if decide (tint (tableFor r) w = k) && rest (close (tableFor r) w) then 1 else 0) =
    coeff r k.d k.a k.b := by
  have hT := validFor r
  have e : coeff r k.d k.a k.b =
      total (points r k.d) (fun s => if decide (skip s = k.a ∧ mingarc k.d s = k.b) then 1 else 0) := by
    apply totEq
    intro s _
    by_cases t : skip s = k.a ∧ mingarc k.d s = k.b
    · rw [ite_eq_left t,ite_eq_left (decide_eq_true t)]
    · rw [ite_eq_right t,ite_eq_right (fun q => t (of_decide_eq_true q))]
  rw [e]
  apply transfer (poolUnique hT _) (pointsUnique _ _) _ _
    (fun w => decode (close (tableFor r) w)) (fun s => openS (tableFor r) (encode r k.d s))
  · intro w hw p
    have pp := both p
    have c : tint (tableFor r) w = k := of_decide_eq_true pp.1
    have o := closeOK (poolOut hw).1
    have sc : score (tableFor r) (close (tableFor r) w) = k := (colorRest hT o pp.2).symm.trans c
    have d := decodeFacts o pp.2
    dsimp only at d
    rw [sc] at d
    refine ⟨pointsMem.mpr d.1,decide_eq_true ⟨d.2.2.1,d.2.2.2⟩,?_⟩
    rw [d.2.1]
    exact openClose (poolOut hw).2
  · intro s hs p
    obtain ⟨ok,q,back,sc⟩ := encodeFacts (pointsMem.mp hs)
    have pe := of_decide_eq_true p
    rw [pe.1,pe.2] at sc
    have c := closeOpen ok
    have ww : (weight (tableFor r) (openS (tableFor r) (encode r k.d s)).v).d ≤ k.d := by
      have u := closeScore hT (w := openS (tableFor r) (encode r k.d s)) ok.1
      rw [c,sc] at u
      have v := congrArg Wt.d u
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq v.symm)
    refine ⟨poolIn ok.1 (tabFull _ _) ww,?_,?_⟩
    · rw [c,q]
      have cc : tint (tableFor r) (openS (tableFor r) (encode r k.d s)) = k := by
        change color _ (close _ _) = _
        rw [c,colorRest hT ok q,sc]
      rw [cc,decide_eq_true rfl]; rfl
    · rw [c,back]

theorem addZero {T : Table} {k l : Wt} {u : Vec} (h : add k (weight T u) = l) (d : k.d = l.d) :
    (weight T u).d = 0 := by
  have e := congrArg Wt.d h
  change k.d + (weight T u).d = l.d at e
  rw [← d] at e
  exact cancel ((Nat.add_comm _ _).trans (e.trans (Nat.zero_add _).symm))

theorem zeroVec {T : Table} {u : Vec} (h : (weight T u).d = 0) (f : u.length = T.size) :
    u = tab T.size (fun _ => 0) := by
  refine (readTab T.size u f).symm.trans (tabEq ?_)
  intro j hj
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (contained (ixIn.mpr hj) (readV u)) (Nat.le_of_eq h))

theorem shiftsTop {T : Table} {l k : Wt} (d : k.d = l.d) :
    shifts T l.d l k = if k = l then 1 else 0 := by
  have w0 : weight T (tab T.size (fun _ => 0)) = zeroW := (weightTab _).trans valueZero
  by_cases e : k = l
  · rw [ite_eq_left e]
    have z : tab T.size (fun _ => 0) ∈ vectors T.size l.d := by
      have t := vectorsIn (v := tab T.size (fun _ => 0)) (m := l.d) (fun j hj => by
        rw [tabFull] at hj
        rw [tabRead _ _ hj]; exact Nat.zero_le _)
      rw [tabFull] at t
      exact t
    refine (focus (vectorsUnique _ _) z _ ?_).trans ?_
    · intro u hu n
      exact ite_eq_right (fun t => n (zeroVec (addZero t d) (vecFull hu).1))
    · exact ite_eq_left (by rw [w0,e]; rfl)
  · rw [ite_eq_right e]
    apply totOff
    intro u hu
    apply ite_eq_right
    intro t
    rw [zeroVec (addZero t d) (vecFull hu).1,w0] at t
    exact e t
theorem shiftsHigh {T : Table} {m : Nat} {l k : Wt} (h : l.d < k.d) : shifts T m l k = 0 := by
  apply totOff
  intro u _
  apply ite_eq_right
  intro t
  have e := congrArg Wt.d t
  change k.d + _ = l.d at e
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)))

def lower (T : Table) (l k : Wt) : Nat := if k.d < l.d then shifts T l.d l k else 0

theorem shiftsSplit (T : Table) (l k : Wt) :
    shifts T l.d l k = lower T l k + (if k = l then 1 else 0) := by
  unfold lower
  by_cases a : k.d < l.d
  · rw [ite_eq_left a,ite_eq_right (fun e : k = l => Nat.lt_irrefl _ (e ▸ a))]; rfl
  · rw [ite_eq_right a,Nat.zero_add]
    by_cases b : k.d = l.d
    · exact shiftsTop b
    · rw [ite_eq_right (fun e : k = l => b (congrArg Wt.d e))]
      exact shiftsHigh (Nat.lt_of_le_of_ne (Nat.le_of_not_lt a) (Ne.symm b))

theorem labelsFlip (T : Table) (k : Wt) :
    labels T (flip k) = total (atoms T) (fun x => if flip (label T x) = k then 1 else 0) := by
  apply totEq
  intro x _
  by_cases t : label T x = flip k
  · rw [ite_eq_left t,ite_eq_left (flipIff t)]
  · rw [ite_eq_right t,ite_eq_right (fun q => t (flipIff q.symm).symm)]

theorem balanced_of_tints {T : Table} (hT : Valid T)
    (h : ∀ k, tints T k.d k = tints T k.d (flip k)) : Balanced T := by
  have go : ∀ n, ∀ k : Wt, k.d < n → labels T k = labels T (flip k) := by
    intro n
    induction n with
    | zero => intro k l; exact (Nat.not_succ_le_zero _ l).elim
    | succ n ih =>
      intro k l
      have a := h k
      rw [tintsSum hT,tintsSum hT] at a
      rw [totEq (atoms T) (fun x _ => shiftsFlip hT k.d k (label T x)),
        totEq (atoms T) (fun x _ => shiftsSplit T k (label T x)),
        totEq (atoms T) (fun x _ => shiftsSplit T k (flip (label T x))),
        totPlus,totPlus] at a
      have b : total (atoms T) (fun x => lower T k (label T x)) =
          total (atoms T) (fun x => lower T k (flip (label T x))) := by
        refine regroup (atoms T) (label T) (fun x => flip (label T x)) (lower T k) ?_
        intro u
        by_cases s : u.d < k.d
        · have i : labels T u = labels T (flip u) := ih u (Nat.lt_of_lt_of_le s (Nat.le_of_lt_succ l))
          rw [labelsFlip] at i
          exact congrArg (lower T k u * ·) i
        · have z : lower T k u = 0 := ite_eq_right s
          rw [z,Nat.zero_mul,Nat.zero_mul]
      rw [b,Nat.add_comm,Nat.add_comm (total (atoms T) (fun x => lower T k (flip (label T x))))] at a
      have c := cancel a
      rw [labelsFlip]
      exact c
  exact fun k => go (k.d+1) k (Nat.lt_succ_self _)

theorem balanced_of_symmetric {r : Nat} (h : Symmetric r) : Balanced (tableFor r) := by
  have hT := validFor r
  apply balanced_of_tints hT
  intro k
  unfold tints
  rw [splitCount _ (fun w => decide (tint (tableFor r) w = k)) (fun w => rest (close (tableFor r) w)),
    splitCount _ (fun w => decide (tint (tableFor r) w = flip k)) (fun w => rest (close (tableFor r) w)),
    movingSym hT k,restCount r k]
  have e := restCount r (flip k)
  change total (pool (tableFor r) k.d) _ = coeff r k.d k.b k.a at e
  rw [e,h k.d k.a k.b]

theorem symmetric_iff_balanced (r : Nat) : Symmetric r ↔ Balanced (tableFor r) :=
  ⟨balanced_of_symmetric,fun h m => (exchangeSums (F := tau r m) (fun _ g => point_result r h m g)).1⟩

#print axioms restCount
#print axioms balanced_of_tints
#print axioms balanced_of_symmetric
#print axioms symmetric_iff_balanced
#print axioms transfer
#print axioms regroup
#print axioms movingSym
#print axioms shiftsFlip
#print axioms tintsSum
end Narayana
