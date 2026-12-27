import WidthFive.Model
namespace WidthFive
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 6000000

inductive Chord where
  | c05 | c01 | c23 | c45 | c12 | c34 | c04 | c03 | c02 | c35 | c15 | c13 | c14 | c24 | c25
open Chord
def ends : Chord → Nat × Nat
  | c05 => (0,5)
  | c01 => (0,1)
  | c23 => (2,3)
  | c45 => (4,5)
  | c12 => (1,2)
  | c34 => (3,4)
  | c04 => (0,4)
  | c03 => (0,3)
  | c02 => (0,2)
  | c35 => (3,5)
  | c15 => (1,5)
  | c13 => (1,3)
  | c14 => (1,4)
  | c24 => (2,4)
  | c25 => (2,5)

def mult (l : Bag) : Chord → Nat
  | c05 => l.o
  | c01 => l.a
  | c23 => l.w
  | c45 => l.x
  | c12 => l.A
  | c34 => l.b
  | c04 => l.B
  | c03 => l.C
  | c02 => l.z
  | c35 => l.c
  | c15 => l.e
  | c13 => l.u
  | c14 => l.d
  | c24 => l.f
  | c25 => l.g

def mirrorChord : Chord → Chord
  | c05 => c05
  | c01 => c45
  | c23 => c23
  | c45 => c01
  | c12 => c34
  | c34 => c12
  | c04 => c15
  | c03 => c25
  | c02 => c35
  | c35 => c02
  | c15 => c04
  | c13 => c24
  | c14 => c14
  | c24 => c13
  | c25 => c03

theorem bounds (s : Chord) : (ends s).1 < (ends s).2 ∧ (ends s).2 < 6 := by
  cases s <;> decide
theorem uniqueChord (s t : Chord) (h : ends s = ends t) : s = t := by
  cases s <;> cases t <;> first | rfl | (exfalso; revert h; decide)
theorem belowSix (i : Nat) (h : i < 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
  | inl p => exact .inr (.inr (.inr (.inr (.inr p))))
  | inr p =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with
    | inl q => exact .inr (.inr (.inr (.inr (.inl q))))
    | inr q =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with
      | inl r => exact .inr (.inr (.inr (.inl r)))
      | inr r =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with
        | inl t => exact .inr (.inr (.inl t))
        | inr t =>
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with
          | inl u => exact .inr (.inl u)
          | inr u => exact .inl (Nat.le_antisymm (Nat.le_of_lt_succ u) (Nat.zero_le _))
theorem allChords (i j : Nat) (h : i < j) (r : j < 6) : ∃ s, ends s = (i,j) := by
  have a := belowSix i (Nat.lt_trans h r)
  have b := belowSix j r
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨c05,rfl⟩
      | exact ⟨c01,rfl⟩
      | exact ⟨c23,rfl⟩
      | exact ⟨c45,rfl⟩
      | exact ⟨c12,rfl⟩
      | exact ⟨c34,rfl⟩
      | exact ⟨c04,rfl⟩
      | exact ⟨c03,rfl⟩
      | exact ⟨c02,rfl⟩
      | exact ⟨c35,rfl⟩
      | exact ⟨c15,rfl⟩
      | exact ⟨c13,rfl⟩
      | exact ⟨c14,rfl⟩
      | exact ⟨c24,rfl⟩
      | exact ⟨c25,rfl⟩
      | (exfalso; revert h; decide)

theorem vertexAction (s : Chord) :
    ends (mirrorChord s) = (5-(ends s).2,5-(ends s).1) := by cases s <;> decide
theorem countAction (l : Bag) (s : Chord) :
    mult (reflect l) (mirrorChord s) = mult l s := by cases s <;> rfl

def crosses (a b : Chord) : Prop :=
  let p := ends a
  let q := ends b
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)
local instance crossingDec (a b : Chord) : Decidable (crosses a b) := by
  unfold crosses; infer_instance

theorem geometric (l : Bag) : Clear l ↔
    ∀ a b, crosses a b → mult l a = 0 ∨ mult l b = 0 := by
  constructor
  · intro h a b r
    obtain ⟨hBc,hBe,hBg,hze,hzu,hzd,hcd,hcf,hCe,hCd,hCf,hCg,huf,hug,hdg⟩ := h
    cases a <;> cases b <;> first
      | (exfalso; revert r; decide)
      | exact hBc
      | exact Or.symm hBc
      | exact hBe
      | exact Or.symm hBe
      | exact hBg
      | exact Or.symm hBg
      | exact hze
      | exact Or.symm hze
      | exact hzu
      | exact Or.symm hzu
      | exact hzd
      | exact Or.symm hzd
      | exact hcd
      | exact Or.symm hcd
      | exact hcf
      | exact Or.symm hcf
      | exact hCe
      | exact Or.symm hCe
      | exact hCd
      | exact Or.symm hCd
      | exact hCf
      | exact Or.symm hCf
      | exact hCg
      | exact Or.symm hCg
      | exact huf
      | exact Or.symm huf
      | exact hug
      | exact Or.symm hug
      | exact hdg
      | exact Or.symm hdg
  · intro h
    exact ⟨h c04 c35 (by decide),
      h c04 c15 (by decide),
      h c04 c25 (by decide),
      h c02 c15 (by decide),
      h c02 c13 (by decide),
      h c02 c14 (by decide),
      h c35 c14 (by decide),
      h c35 c24 (by decide),
      h c03 c15 (by decide),
      h c03 c14 (by decide),
      h c03 c24 (by decide),
      h c03 c25 (by decide),
      h c13 c24 (by decide),
      h c13 c25 (by decide),
      h c14 c25 (by decide)⟩

#print axioms geometric
#print axioms allChords
#print axioms vertexAction
#print axioms countAction
end WidthFive
