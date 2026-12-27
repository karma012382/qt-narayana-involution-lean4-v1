import WidthSix.Table
import WidthSix.Digits
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def low (s : Bits) : List Bits := [false::s,true::s]
def masks (js : List Nat) : List Bits := js.foldr (fun _ ss => bindL ss low) [[]]
def block (r : Row) : List Atom := bindL (masks r.extra) (fun s => [⟨r,s⟩])
def atoms := bindL rows block
def Legal (x : Atom) := x.r ∈ rows ∧ x.bits.length = x.r.extra.length

theorem mlow {s t : Bits} (h : s ∈ low t) : ∃ b, s = b::t :=
  (mcons h).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,msing e⟩)

theorem maskMem (js : List Nat) (s : Bits) : s ∈ masks js ↔ s.length = js.length := by
  induction js generalizing s with
  | nil =>
    constructor
    · intro h; rw [msing (show s ∈ [[]] from h)]; rfl
    · intro h; cases s with
      | nil => exact .head _
      | cons _ _ => exact (WidthFour.nz _ h).elim
  | cons j js ih =>
    change s ∈ bindL (masks js) low ↔ _
    constructor
    · intro h
      obtain ⟨t,m,e⟩ := mbind.mp h
      obtain ⟨b,rfl⟩ := mlow e
      exact congrArg Nat.succ ((ih t).mp m)
    · intro h
      cases s with
      | nil => exact (WidthFour.nz _ h.symm).elim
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

theorem inBlock {x : Atom} {r : Row} :
    x ∈ block r ↔ x.r = r ∧ x.bits.length = r.extra.length := by
  constructor
  · intro h
    obtain ⟨s,m,e⟩ := mbind.mp h
    cases msing e
    exact ⟨rfl,(maskMem _ _).mp m⟩
  · rintro ⟨rfl,h⟩
    exact mbind.mpr ⟨x.bits,(maskMem _ _).mpr h,.head _⟩

theorem inAtoms {x : Atom} : x ∈ atoms ↔ Legal x := by
  constructor
  · intro h
    obtain ⟨r,m,e⟩ := mbind.mp h
    obtain ⟨rfl,l⟩ := inBlock.mp e
    exact ⟨m,l⟩
  · intro h
    exact mbind.mpr ⟨_,h.1,inBlock.mpr ⟨rfl,h.2⟩⟩

theorem rowsUnique : Unique rows := (uniqOK rows).2 (by decide +kernel)
theorem atomsUnique : Unique atoms := by
  apply ubind (f := block) rowsUnique
  · intro r
    apply ubind (f := fun s => [Atom.mk r s]) (masksUnique _)
    · intro s; exact .cons (fun e => by cases e) .nil
    · intro s t a h k
      exact congrArg Atom.bits ((msing h).symm.trans (msing k))
  · intro r u x h k
    exact (inBlock.mp h).1.symm.trans (inBlock.mp k).1

theorem maskTotal (j : Nat) (js : List Nat) (f : Bits → Nat) :
    total (masks (j::js)) f = total (masks js) (fun s => f (false::s)) +
                               total (masks js) (fun s => f (true::s)) := by
  change total (bindL (masks js) low) f = _
  rw [totBind,← totPlus]; rfl

theorem blockTotal (r : Row) (f : Atom → Nat) :
    total (block r) f = total (masks r.extra) (fun s => f ⟨r,s⟩) := by
  unfold block
  rw [totBind]; rfl

theorem maskCount (js : List Nat) : total (masks js) (fun _ => 1) = 2 ^ js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [maskTotal,ih,List.length_cons,Nat.pow_succ,Nat.mul_succ,Nat.mul_one]

theorem cardinality : atoms.length = 11010048 := by
  rw [← totOne,atoms,totBind]
  have h : total rows (fun r => 2 ^ r.extra.length) = 11010048 := by decide +kernel
  refine Eq.trans (totEq rows ?_) h
  intro r _
  rw [blockTotal,maskCount]

def maxSel (js : List Nat) := js.foldr (fun j w => add (slot j) w) zeroW
def within (u v : W) := u.d ≤ v.d ∧ u.a ≤ v.a ∧ u.b ≤ v.b
theorem addWithin (w : W) {u v : W} (h : within u v) : within (add w u) (add w v) :=
  ⟨Nat.add_le_add_left h.1 _,Nat.add_le_add_left h.2.1 _,Nat.add_le_add_left h.2.2 _⟩

theorem selWithin (js : List Nat) (s : Bits) : within (selected js s) (maxSel js) := by
  induction js generalizing s with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | cons j js ih =>
    cases s with
    | nil => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    | cons b s =>
      cases b with
      | true => exact addWithin (slot j) (ih s)
      | false =>
        have h := ih s
        exact ⟨Nat.le_trans h.1 (Nat.le_add_left _ (slot j).d),
          Nat.le_trans h.2.1 (Nat.le_add_left _ (slot j).a),
          Nat.le_trans h.2.2 (Nat.le_add_left _ (slot j).b)⟩

def smallRow (r : Row) : Bool :=
  let v := add r.base (maxSel r.extra)
  decide (v.d < 23 ∧ v.a < 44 ∧ v.b < 44)

theorem allSmall : every rows smallRow = true := by decide +kernel
theorem labelSmall {x : Atom} (h : Legal x) : Small (label x) := by
  have e : Small (add x.r.base (maxSel x.r.extra)) := by
    unfold Small; exact of_decide_eq_true (eAll allSmall h.1)
  have z := addWithin x.r.base (selWithin x.r.extra x.bits)
  have u : Small (raw x) := ⟨Nat.lt_of_le_of_lt z.1 e.1,Nat.lt_of_le_of_lt z.2.1 e.2.1,
    Nat.lt_of_le_of_lt z.2.2 e.2.2⟩
  unfold label
  cases odd x.bits
  · exact u
  · exact flipSmall u

#print axioms atomsUnique
#print axioms cardinality
#print axioms labelSmall
end WidthSix
