import Narayana.Charge

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def low (s : Bits) : List Bits := [false::s,true::s]
def masks (js : List Nat) : List Bits := js.foldr (fun _ ss => bindL ss low) [[]]
def block (r : Line) : List Atom := (masks r.extra).map (Atom.mk r)
def atoms (T : Table) : List Atom := bindL T.lines block

theorem mlow {s t : Bits} (h : s ∈ low t) : ∃ b, s = b::t :=
  (mcons h).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,msing e⟩)

theorem maskMem (js : List Nat) (s : Bits) : s ∈ masks js ↔ s.length = js.length := by
  induction js generalizing s with
  | nil =>
    constructor
    · intro h; rw [msing (show s ∈ [[]] from h)]; rfl
    · intro h; cases s with
      | nil => exact .head _
      | cons _ _ => exact (nz _ h).elim
  | cons j js ih =>
    change s ∈ bindL (masks js) low ↔ _
    constructor
    · intro h
      obtain ⟨t,m,e⟩ := mbind.mp h
      obtain ⟨b,rfl⟩ := mlow e
      exact congrArg Nat.succ ((ih t).mp m)
    · intro h
      cases s with
      | nil => exact (nz _ h.symm).elim
      | cons b s =>
        refine mbind.mpr ⟨s,(ih s).mpr (Nat.succ.inj h),?_⟩
        cases b
        · exact .head _
        · exact .tail _ (.head _)

theorem masksUnique (js : List Nat) : Unique (masks js) := by
  induction js with
  | nil => exact .cons (fun e => by cases e) .nil
  | cons j js ih =>
    apply ubind (f := low) ih
    · intro x
      exact .cons (fun h => by cases msing h) (.cons (fun h => by cases h) .nil)
    · intro x y b hx hy
      obtain ⟨_,rfl⟩ := mlow hx
      obtain ⟨_,e⟩ := mlow hy
      cases e
      rfl

theorem masksLen (js : List Nat) : (masks js).length = 2 ^ js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (bindL (masks js) low).length = _
    rw [bindLen (masks js) low 2 (fun _ => rfl),ih]; rfl

theorem inBlock {x : Atom} {r : Line} :
    x ∈ block r ↔ x.r = r ∧ x.bits.length = r.extra.length := by
  constructor
  · intro h
    obtain ⟨s,m,e⟩ := memMap.mp h
    cases e
    exact ⟨rfl,(maskMem _ _).mp m⟩
  · rintro ⟨rfl,h⟩
    exact memMap.mpr ⟨x.bits,(maskMem _ _).mpr h,rfl⟩

variable {T : Table}

theorem inAtoms {x : Atom} : x ∈ atoms T ↔ Legal T x := by
  constructor
  · intro h
    obtain ⟨r,m,e⟩ := mbind.mp h
    obtain ⟨rfl,l⟩ := inBlock.mp e
    exact ⟨m,l⟩
  · intro h
    exact mbind.mpr ⟨_,h.1,inBlock.mpr ⟨rfl,h.2⟩⟩

theorem atomsUnique (h : Unique T.lines) : Unique (atoms T) := by
  apply ubind (f := block) h
  · intro r
    exact mapUnique (masksUnique _) _ (fun s t _ _ e => congrArg Atom.bits e)
  · intro r u x h k
    exact (inBlock.mp h).1.symm.trans (inBlock.mp k).1

theorem blockTotal (r : Line) (f : Atom → Nat) :
    total (block r) f = total (masks r.extra) (fun s => f ⟨r,s⟩) := totMap _ _ _

def bucket (T : Table) (k : Wt) : List Atom := sift (fun x => decide (label T x = k)) (atoms T)

def labels (T : Table) (k : Wt) : Nat := total (atoms T) (fun x => if label T x = k then 1 else 0)

def Balanced (T : Table) : Prop := ∀ k, labels T k = labels T (flip k)

theorem bucketMem {k : Wt} {x : Atom} : x ∈ bucket T k ↔ Legal T x ∧ label T x = k := by
  constructor
  · intro h
    have e := siftMem.mp h
    exact ⟨inAtoms.mp e.1,of_decide_eq_true e.2⟩
  · rintro ⟨h,e⟩
    exact siftMem.mpr ⟨inAtoms.mpr h,decide_eq_true e⟩

theorem bucketLen (k : Wt) : (bucket T k).length = labels T k := by
  rw [bucket,siftLength]
  apply totEq
  intro x _
  by_cases e : label T x = k
  · rw [ite_eq_left e,ite_eq_left (decide_eq_true e)]
  · rw [ite_eq_right e,ite_eq_right (fun h => e (of_decide_eq_true h))]

def mate (T : Table) (x : Atom) : Atom :=
  if label T x = flip (label T x) then x else
    pick x (bucket T (flip (label T x))) (rank x (bucket T (label T x)))

theorem pickAny {A : Type} (d e : A) {xs : List A} {n : Nat} (h : n < xs.length) :
    pick d xs n = pick e xs n := by
  induction xs generalizing n with
  | nil => exact (Nat.not_succ_le_zero _ h).elim
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih (Nat.le_of_succ_le_succ h)

theorem mateSpec (hT : Valid T) (hb : Balanced T) {x : Atom} (h : Legal T x) :
    Legal T (mate T x) ∧ label T (mate T x) = flip (label T x) ∧
    rank (mate T x) (bucket T (flip (label T x))) = rank x (bucket T (label T x)) ∧
    mate T (mate T x) = x := by
  by_cases e : label T x = flip (label T x)
  · have m : mate T x = x := ite_eq_left e
    rw [m,m]; exact ⟨h,e,by rw [← e],rfl⟩
  have m : x ∈ bucket T (label T x) := bucketMem.mpr ⟨h,rfl⟩
  obtain ⟨lt,r⟩ := rankPick x m
  have lt' : rank x (bucket T (label T x)) < (bucket T (flip (label T x))).length := by
    rw [bucketLen,← hb (label T x),← bucketLen]; exact lt
  have q : mate T x ∈ bucket T (flip (label T x)) ∧
      rank (mate T x) (bucket T (flip (label T x))) = rank x (bucket T (label T x)) := by
    rw [mate,ite_eq_right e]
    exact pickRank x (siftUnique _ (atomsUnique hT.linesU)) _ lt'
  obtain ⟨ha,hl⟩ := bucketMem.mp q.1
  refine ⟨ha,hl,q.2,?_⟩
  have back : mate T (mate T x) = pick (mate T x) (bucket T (label T x))
      (rank (mate T x) (bucket T (flip (label T x)))) := by
    rw [mate,hl,flip_flip,ite_eq_right (Ne.symm e)]
  rw [back,q.2,pickAny _ x lt,r]

theorem mateOK (hT : Valid T) (hb : Balanced T) {x : Atom} (h : Legal T x) :
    Legal T (mate T x) ∧ label T (mate T x) = flip (label T x) ∧ mate T (mate T x) = x :=
  ⟨(mateSpec hT hb h).1,(mateSpec hT hb h).2.1,(mateSpec hT hb h).2.2.2⟩

def same (T : Table) (x : Atom) : Bool := decide (odd (mate T x).bits = odd x.bits)

theorem mateWeight (hT : Valid T) (hb : Balanced T) {x : Atom} (h : Legal T x) :
    raw T (mate T x) = turn (same T x) (raw T x) := by
  have e := (mateOK hT hb h).2.1
  unfold label at e
  unfold same
  cases a : odd (mate T x).bits <;> cases b : odd x.bits <;> rw [a,b] at e
  · exact e
  · exact e
  · exact congrArg flip e
  · exact congrArg flip e

def twist (T : Table) (p : Bool) (v : Vec) : Vec := if p then reflect T v else v
def put (T : Table) (x : Atom) (v : Vec) : State := ⟨x,reserve T x v⟩
def M (T : Table) (z : State) : State :=
  put T (mate T z.x) (twist T (same T z.x) (free T z.x z.v))

theorem sameMate (hT : Valid T) (hb : Balanced T) {x : Atom} (h : Legal T x) :
    same T (mate T x) = same T x := by
  unfold same
  rw [(mateOK hT hb h).2.2]
  cases odd x.bits <;> cases odd (mate T x).bits <;> rfl

theorem twistFull (p : Bool) {v : Vec} (h : Full T v) : Full T (twist T p v) := by
  cases p
  · exact h
  · exact tabFull _ _
theorem twistTwice (hT : Valid T) (p : Bool) {v : Vec} (h : Full T v) :
    twist T p (twist T p v) = v := by
  cases p
  · rfl
  · exact reflect_reflect hT h
theorem twistW (hT : Valid T) (p : Bool) (v : Vec) :
    weight T (twist T p v) = turn p (weight T v) := by
  cases p
  · rfl
  · exact reflectWeight hT v

theorem putOK {x : Atom} (h : Legal T x) (v : Vec) : OK T (put T x v) :=
  ⟨h,tabFull _ _,assigned _ _⟩
theorem putScore (hT : Valid T) {x : Atom} (h : Legal T x) (v : Vec) :
    score T (put T x v) = add (raw T x) (weight T v) := by
  change add x.r.base (weight T (reserve T x v)) = _
  rw [reserveW hT h,← plusA]; rfl

theorem M_ok (hT : Valid T) (hb : Balanced T) {z : State} (h : OK T z) : OK T (M T z) :=
  putOK (mateOK hT hb h.1).1 _

theorem Mput (x : Atom) {v : Vec} (h : Full T v) :
    M T (put T x v) = put T (mate T x) (twist T (same T x) v) := by
  change put T (mate T x) (twist T (same T x) (free T x (reserve T x v))) = _
  rw [released x h]

theorem unpack {z : State} (h : OK T z) : put T z.x (free T z.x z.v) = z := by
  rw [put,reserved h.2.1 h.2.2]

theorem M_twice (hT : Valid T) (hb : Balanced T) {z : State} (h : OK T z) : M T (M T z) = z := by
  have f : Full T (free T z.x z.v) := tabFull _ _
  change M T (put T (mate T z.x) (twist T (same T z.x) (free T z.x z.v))) = z
  rw [Mput _ (twistFull _ f),sameMate hT hb h.1,(mateOK hT hb h.1).2.2,twistTwice hT _ f,unpack h]

theorem M_mass (hT : Valid T) (hb : Balanced T) {z : State} (h : OK T z) :
    score T (M T z) = turn (same T z.x) (score T z) := by
  have k := putScore hT h.1 (free T z.x z.v)
  rw [unpack h] at k
  rw [M,putScore hT (mateOK hT hb h.1).1,twistW hT,mateWeight hT hb h.1,k,turn_add]

theorem M_color (hT : Valid T) (hb : Balanced T) {z : State} (h : OK T z) :
    color T (M T z) = flip (color T z) := by
  unfold color
  rw [M_mass hT hb h]
  change turn (odd (mate T z.x).bits) (turn (same T z.x) _) = _
  unfold same
  cases odd (mate T z.x).bits <;> cases odd z.x.bits <;> rfl

theorem depth (z : State) : (color T z).d = (score T z).d := by
  unfold color; cases odd z.x.bits <;> rfl
theorem M_depth (hT : Valid T) (hb : Balanced T) {z : State} (h : OK T z) :
    (score T (M T z)).d = (score T z).d := by
  rw [← depth,M_color hT hb h]; exact depth z

#print axioms mateSpec
#print axioms M_twice
#print axioms M_mass
#print axioms M_color
#print axioms masksLen
end Narayana
