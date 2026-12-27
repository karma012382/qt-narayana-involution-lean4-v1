import WidthFour.Exchange
namespace WidthFour
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 800000

inductive Chord where
  | c23 | c01 | c04 | c12 | c34 | c14 | c03 | c02 | c24 | c13
open Chord

def ends : Chord → Nat × Nat
  | c23 => (2,3)
  | c01 => (0,1)
  | c04 => (0,4)
  | c12 => (1,2)
  | c34 => (3,4)
  | c14 => (1,4)
  | c03 => (0,3)
  | c02 => (0,2)
  | c24 => (2,4)
  | c13 => (1,3)

def mult (l : Bag) : Chord → Nat
  | c23 => l.o
  | c01 => l.a
  | c04 => l.b
  | c12 => l.c
  | c34 => l.e
  | c14 => l.w
  | c03 => l.u
  | c02 => l.v
  | c24 => l.d
  | c13 => l.f

def mirrorChord : Chord → Chord
  | c23 => c23
  | c01 => c04
  | c04 => c01
  | c12 => c34
  | c34 => c12
  | c14 => c14
  | c03 => c02
  | c02 => c03
  | c24 => c13
  | c13 => c24

def mirrorVertex (i : Nat) := if i = 0 then 0 else 5-i

theorem chordBounds (a : Chord) : (ends a).1 < (ends a).2 ∧ (ends a).2 < 5 := by
  cases a <;> decide

theorem chordUnique (a b : Chord) (h : ends a = ends b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

theorem small (j : Nat) (h : j < 5) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
  | inl e => exact .inr (.inr (.inr (.inr e)))
  | inr e =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with
    | inl t => exact .inr (.inr (.inr (.inl t)))
    | inr t =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with
      | inl a => exact .inr (.inr (.inl a))
      | inr a =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with
        | inl b => exact .inr (.inl b)
        | inr b => exact .inl (Nat.le_antisymm (Nat.le_of_lt_succ b) (Nat.zero_le j))

theorem chordCover (i j : Nat) (h : i < j) (k : j < 5) : ∃ a, ends a = (i,j) := by
  have hi := small i (Nat.lt_trans h k)
  have hj := small j k
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨c23,rfl⟩
      | exact ⟨c01,rfl⟩
      | exact ⟨c04,rfl⟩
      | exact ⟨c12,rfl⟩
      | exact ⟨c34,rfl⟩
      | exact ⟨c14,rfl⟩
      | exact ⟨c03,rfl⟩
      | exact ⟨c02,rfl⟩
      | exact ⟨c24,rfl⟩
      | exact ⟨c13,rfl⟩
      | (exfalso; revert h; decide)

theorem vertexAction (a : Chord) :
    let x := mirrorVertex (ends a).1
    let y := mirrorVertex (ends a).2
    ends (mirrorChord a) = (min x y,max x y) := by
  cases a <;> decide

theorem countAction (l : Bag) (a : Chord) :
    mult (reflect l) (mirrorChord a) = mult l a := by cases a <;> rfl

theorem countsDetermine (l r : Bag) (h : ∀ a, mult l a = mult r a) : l = r := by
  cases l; cases r
  have h0 := h c23
  have h1 := h c01
  have h2 := h c04
  have h3 := h c12
  have h4 := h c34
  have h5 := h c14
  have h6 := h c03
  have h7 := h c02
  have h8 := h c24
  have h9 := h c13
  dsimp only [mult] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

theorem massCounts (l : Bag) : mass l =
    mult l c23 + mult l c01 + mult l c04 + mult l c12 + mult l c34 + mult l c14 + mult l c03 + mult l c02 + mult l c24 + mult l c13 := rfl

def cross (a b : Chord) : Prop :=
  let p := ends a
  let q := ends b
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

local instance (a b : Chord) : Decidable (cross a b) := by unfold cross; infer_instance

theorem geometric (l : Bag) : Clear l ↔ ∀ a b, cross a b → Free (mult l a) (mult l b) := by
  constructor
  · intro h a b hc
    obtain ⟨df,du,fv,vw,uw⟩ := h
    cases a <;> cases b <;>
      first
        | exact df
        | exact du
        | exact fv
        | exact vw
        | exact uw
        | exact Or.symm df
        | exact Or.symm du
        | exact Or.symm fv
        | exact Or.symm vw
        | exact Or.symm uw
        | (exfalso; revert hc; decide)
  · intro h
    exact ⟨h c24 c13 (by decide),h c24 c03 (by decide),h c13 c02 (by decide),
           h c02 c14 (by decide),h c03 c14 (by decide)⟩

#print axioms chordCover
#print axioms chordUnique
#print axioms vertexAction
#print axioms countAction
#print axioms geometric
end WidthFour
