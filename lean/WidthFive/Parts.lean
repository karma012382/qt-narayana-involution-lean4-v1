import WidthFive.Domains

namespace WidthFive
open Cert
set_option linter.unusedVariables false
set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

theorem tinyCase (l : Bag) (hyp : Tiny l) :
    ((((l.d + l.e) + l.f) + l.g) ≤ 0) := by
  let o := l.o
  let a := l.a
  let w := l.w
  let x := l.x
  let A := l.A
  let b := l.b
  let B := l.B
  let C := l.C
  let z := l.z
  let c := l.c
  let e := l.e
  let u := l.u
  let d := l.d
  let f := l.f
  let g := l.g
  exact (eqL hyp.1)

#print axioms tinyCase

theorem tinyFinal (l : Bag) (hyp : Tiny3 l) :
    (((((l.d + l.e) + l.f) + l.g) ≤ 0) ∧ (((l.B = 0) ∨ (l.c = 0)) ∧ (((l.B = 0) ∨ (l.e = 0)) ∧ (((l.B = 0) ∨ (l.g = 0)) ∧ (((l.z = 0) ∨ (l.e = 0)) ∧ (((l.z = 0) ∨ (l.u = 0)) ∧ (((l.z = 0) ∨ (l.d = 0)) ∧ (((l.c = 0) ∨ (l.d = 0)) ∧ (((l.c = 0) ∨ (l.f = 0)) ∧ (((l.C = 0) ∨ (l.e = 0)) ∧ (((l.C = 0) ∨ (l.d = 0)) ∧ (((l.C = 0) ∨ (l.f = 0)) ∧ (((l.C = 0) ∨ (l.g = 0)) ∧ (((l.u = 0) ∨ (l.f = 0)) ∧ (((l.u = 0) ∨ (l.g = 0)) ∧ ((l.d = 0) ∨ (l.g = 0))))))))))))))))) := by
  let o := l.o
  let a := l.a
  let w := l.w
  let x := l.x
  let A := l.A
  let b := l.b
  let B := l.B
  let C := l.C
  let z := l.z
  let c := l.c
  let e := l.e
  let u := l.u
  let d := l.d
  let f := l.f
  let g := l.g
  refine Or.elim hyp.2.1 ?_ ?_
  · intro hs1
    have p2 : e ≤ 0 :=
      (show e ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le d)) (Nat.add_le_add bad0 (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (cat (atConst 0) (atConst 1) rfl) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    refine Or.elim hyp.2.2 ?_ ?_
    · intro hs3
      have p4 : d ≤ 0 :=
        (show d ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) bad0) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (atConst 0) (atConst 1) rfl) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      have p5 : f ≤ 0 :=
        (show f ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le d)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add bad0 (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      have p6 : g ≤ 0 :=
        (show g ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le d)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add (Nat.zero_le f) bad0))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      exact ⟨(eqL hyp.1), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le B))), ⟨(Or.inr (Nat.le_antisymm p2 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm hs3 (Nat.zero_le u))), ⟨(Or.inr (Nat.le_antisymm p4 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm p4 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p2 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p4 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p6 (Nat.zero_le g))), ⟨(Or.inl (Nat.le_antisymm hs3 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm hs3 (Nat.zero_le u))), (Or.inl (Nat.le_antisymm p4 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · intro hs3
      have p4 : d ≤ 0 :=
        (show d ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) bad0) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (atConst 0) (atConst 1) rfl) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      have p5 : f ≤ 0 :=
        (show f ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le d)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add bad0 (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      have p6 : g ≤ 0 :=
        (show g ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le d)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add (Nat.zero_le f) bad0))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      exact ⟨(eqL hyp.1), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm hs3 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs3 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs3 (Nat.zero_le z))), ⟨(Or.inr (Nat.le_antisymm p4 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p2 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p4 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p6 (Nat.zero_le g))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p6 (Nat.zero_le g))), (Or.inl (Nat.le_antisymm p4 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · intro hs1
    have p2 : e ≤ 0 :=
      (show e ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le d)) (Nat.add_le_add bad0 (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (cat (atConst 0) (atConst 1) rfl) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    have p3 : g ≤ 0 :=
      (show g ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le d)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add (Nat.zero_le f) bad0))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    refine Or.elim hyp.2.2 ?_ ?_
    · intro hs4
      have p5 : d ≤ 0 :=
        (show d ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) bad0) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (atConst 0) (atConst 1) rfl) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      have p6 : f ≤ 0 :=
        (show f ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le d)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add bad0 (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      exact ⟨(eqL hyp.1), ⟨(Or.inr (Nat.le_antisymm hs1 (Nat.zero_le c))), ⟨(Or.inr (Nat.le_antisymm p2 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p3 (Nat.zero_le g))), ⟨(Or.inr (Nat.le_antisymm p2 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm hs4 (Nat.zero_le u))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le d))), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le c))), ⟨(Or.inr (Nat.le_antisymm p2 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm p6 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p3 (Nat.zero_le g))), ⟨(Or.inl (Nat.le_antisymm hs4 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm hs4 (Nat.zero_le u))), (Or.inl (Nat.le_antisymm p5 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · intro hs4
      have p5 : d ≤ 0 :=
        (show d ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) bad0) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (atConst 0) (atConst 1) rfl) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      have p6 : f ≤ 0 :=
        (show f ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le d)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add bad0 (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      exact ⟨(eqL hyp.1), ⟨(Or.inr (Nat.le_antisymm hs1 (Nat.zero_le c))), ⟨(Or.inr (Nat.le_antisymm p2 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p3 (Nat.zero_le g))), ⟨(Or.inl (Nat.le_antisymm hs4 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs4 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs4 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm hs1 (Nat.zero_le c))), ⟨(Or.inr (Nat.le_antisymm p2 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm p6 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p3 (Nat.zero_le g))), ⟨(Or.inr (Nat.le_antisymm p6 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p3 (Nat.zero_le g))), (Or.inl (Nat.le_antisymm p5 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#print axioms tinyFinal

theorem fixedCase (l : Bag) (hyp : Fixed l) :
    ((1 ≤ (((l.d + l.e) + l.f) + l.g)) ∧ ((((l.e + l.f) + l.g) ≤ 0) ∧ (((((l.C + l.c) + l.e) + l.g) = 0) ∧ ((1 ≤ (l.d + l.f)) ∧ ((l.d ≤ 1) ∧ ((l.B ≤ 0) ∨ (l.f ≤ 0))))))) := by
  let o := l.o
  let a := l.a
  let w := l.w
  let x := l.x
  let A := l.A
  let b := l.b
  let B := l.B
  let C := l.C
  let z := l.z
  let c := l.c
  let e := l.e
  let u := l.u
  let d := l.d
  let f := l.f
  let g := l.g
  have p1 : 1 ≤ (((d + e) + f) + g) :=
    (show 1 ≤ (((d + e) + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR hyp.2)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 1) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
  have p2 : ((e + f) + g) ≤ 0 :=
    (show ((e + f) + g) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le C)) (Nat.add_le_add (Nat.zero_le c) bad0)) 0 (cat (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar f) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (atConst 0) (left (left (left (left (left rfl)))))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (left (right (right (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
  have p3 : (((C + c) + e) + g) ≤ 0 :=
    (show (((C + c) + e) + g) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add (Nat.zero_le f) bad0)) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar f) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left (left (left (left rfl)))))) (cat (cat (atConst 0) (cat (atVar f) (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (right (right (right (left (right rfl)))))) (right (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
  have p4 : 1 ≤ (d + f) :=
    (show 1 ≤ (d + f) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (eqR hyp.2) (Nat.zero_le f))) 0 (cat (cat (cat (atVar d) (atVar f) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atConst 1) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 1) (cat (atVar d) (atVar f) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
  have p5 : f ≤ 0 :=
    (show f ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add (Nat.zero_le C) (Nat.zero_le c))) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add bad0 (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar f) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (cat (atConst 0) (atConst 0) rfl) (left (left (left (left (left rfl)))))) (cat (atConst 0) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) rfl) (left (left (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar C) (atVar c) (left (right rfl))) (right (right rfl))) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
  exact ⟨p1, ⟨p2, ⟨(Nat.le_antisymm p3 (Nat.zero_le (((C + c) + e) + g))), ⟨p4, ⟨(eqL hyp.2), (Or.inr p5)⟩⟩⟩⟩⟩

#print axioms fixedCase

theorem sourceCase (l : Bag) (hyp : Source l) :
    ((1 ≤ (((l.d + l.e) + l.f) + l.g)) ∧ (1 ≤ ((l.e + l.f) + l.g))) := by
  let o := l.o
  let a := l.a
  let w := l.w
  let x := l.x
  let A := l.A
  let b := l.b
  let B := l.B
  let C := l.C
  let z := l.z
  let c := l.c
  let e := l.e
  let u := l.u
  let d := l.d
  let f := l.f
  let g := l.g
  refine Or.elim hyp.2 ?_ ?_
  · intro hs1
    have p2 : 1 ≤ (((d + e) + f) + g) :=
      (show 1 ≤ (((d + e) + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (eqR hs1.1) (eqR hs1.2))) 0 (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atConst 0) (atConst 1) rfl) (left (left (left (left rfl))))) (cat (cat (atConst 1) (cat (cat (atVar g) (atVar d) (right (left rfl))) (cat (atVar e) (atVar f) (left (right rfl))) (left (right (right (left rfl))))) (right (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    have p3 : 1 ≤ ((e + f) + g) :=
      (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (Nat.zero_le g) (eqR hs1.2))) 0 (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (cat (atConst 0) (atConst 1) rfl) (left (left (left rfl)))) (cat (cat (atConst 1) (cat (atVar g) (cat (atVar e) (atVar f) (left (right rfl))) (right (right (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
    exact ⟨p2, p3⟩
  · intro hs1
    refine Or.elim hs1 ?_ ?_
    · intro hs2
      have p3 : 1 ≤ (((d + e) + f) + g) :=
        (show 1 ≤ (((d + e) + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs2.2.1) (Nat.add_le_add (Nat.zero_le d) (Nat.zero_le g))) 1 (cat (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 2) (left (left (left (left rfl))))) (cat (atConst 0) (atConst 0) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 1) (cat (atVar e) (atVar f) (left (right rfl))) (right (right rfl))) (cat (atVar d) (atVar g) (left (right rfl))) (right (left (left (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
      have p4 : 1 ≤ ((e + f) + g) :=
        (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs2.2.1 (Nat.zero_le g))) 1 (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (cat (atConst 2) (atConst 0) rfl) (left (left (left rfl)))) (cat (cat (atConst 1) (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (right (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
      exact ⟨p3, p4⟩
    · intro hs2
      refine Or.elim hs2 ?_ ?_
      · intro hs3
        have p4 : 1 ≤ (((d + e) + f) + g) :=
          (show 1 ≤ (((d + e) + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le d)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add (Nat.zero_le f) (eqR hs3.2)))) 0 (cat (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 1) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p5 : 1 ≤ ((e + f) + g) :=
          (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le e)) (Nat.add_le_add (Nat.zero_le f) (eqR hs3.2))) 0 (cat (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (atConst 0) (left (left (left rfl)))) (cat (atConst 0) (atConst 1) rfl) (left (left (left rfl)))) (cat (cat (cat (atConst 1) (atVar e) (right rfl)) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        exact ⟨p4, p5⟩
      · intro hs3
        refine Or.elim hs3 ?_ ?_
        · intro hs4
          have p5 : 1 ≤ (((d + e) + f) + g) :=
            (show 1 ≤ (((d + e) + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le d)) (Nat.add_le_add hs4.2.2.1 (eqR hs4.2.1))) 1 (cat (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 1) (atConst 1) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 1) (atVar d) (right rfl)) (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (left (right (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          have p6 : 1 ≤ ((e + f) + g) :=
            (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs4.2.2.1 (eqR hs4.2.1))) 1 (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (cat (atConst 1) (atConst 1) rfl) (left (left (left rfl)))) (cat (cat (atConst 1) (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (right (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          exact ⟨p5, p6⟩
        · intro hs4
          have p5 : 1 ≤ (((d + e) + f) + g) :=
            (show 1 ≤ (((d + e) + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le d)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add hs4.2.1 (Nat.zero_le f)))) 1 (cat (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 2) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 1) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar g) (atVar f) (right (left rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          have p6 : 1 ≤ ((e + f) + g) :=
            (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le e)) (Nat.add_le_add hs4.2.1 (Nat.zero_le f))) 1 (cat (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (atConst 0) (left (left (left rfl)))) (cat (atConst 2) (atConst 0) rfl) (left (left (left rfl)))) (cat (cat (cat (atConst 1) (atVar e) (right rfl)) (cat (atVar g) (atVar f) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          exact ⟨p5, p6⟩

#print axioms sourceCase

theorem targetCase (l : Bag) (hyp : Target l) :
    ((1 ≤ ((l.e + l.f) + l.g)) ∧ ((((((l.C + l.c) + l.e) + l.g) = 0) ∧ ((1 ≤ (l.d + l.f)) ∧ ((l.d ≤ 1) ∧ ((l.B ≤ 0) ∨ (l.f ≤ 0))))) ∨ (((l.C + l.B) = 0) ∧ ((((l.g + l.z) = 0) ∧ ((1 ≤ l.e) ∧ (((l.c ≤ 0) ∨ (l.d ≤ 0)) ∧ (((l.c ≤ 0) ∨ (l.f ≤ 0)) ∧ ((l.u ≤ 0) ∨ (l.f ≤ 0)))))) ∨ (((l.u + l.d) = 0) ∧ ((1 ≤ l.g) ∧ (((l.z ≤ 0) ∨ (l.e ≤ 0)) ∧ ((l.c ≤ 0) ∨ (l.f ≤ 0))))))))) := by
  let o := l.o
  let a := l.a
  let w := l.w
  let x := l.x
  let A := l.A
  let b := l.b
  let B := l.B
  let C := l.C
  let z := l.z
  let c := l.c
  let e := l.e
  let u := l.u
  let d := l.d
  let f := l.f
  let g := l.g
  refine Or.elim hyp ?_ ?_
  · intro hs1
    have p2 : 1 ≤ ((e + f) + g) :=
      (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs1.2.1) (Nat.add_le_add (Nat.zero_le e) (Nat.zero_le g))) 0 (cat (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (atConst 1) (left (left (left rfl)))) (cat (atConst 0) (atConst 0) rfl) (left (left (left rfl)))) (cat (cat (cat (atConst 1) (atVar f) (right rfl)) (cat (atVar e) (atVar g) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
    have p3 : (((C + c) + e) + g) ≤ 0 :=
      (show (((C + c) + e) + g) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add (Nat.zero_le B) bad0)) 0 (cat (cat (cat (cat (cat (atVar B) (atVar C) (left (right rfl))) (atVar c) (left (left (right rfl)))) (atVar e) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left (left (left (left rfl)))))) (cat (cat (atConst 0) (cat (atVar B) (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (left (right (right (right (right rfl)))))) (right (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
    have p4 : 1 ≤ (d + f) :=
      (show 1 ≤ (d + f) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs1.2.1 (Nat.zero_le d))) 0 (cat (cat (cat (atVar d) (atVar f) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atConst 1) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 1) (cat (atVar f) (atVar d) (right (left rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
    have p5 : B ≤ 0 :=
      (show B ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add bad0 (Nat.zero_le C))) (Nat.add_le_add (Nat.zero_le c) (Nat.add_le_add (Nat.zero_le e) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (cat (atVar B) (atVar C) (left (right rfl))) (atVar c) (left (left (right rfl)))) (atVar e) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left (left (left (left rfl)))))) (cat (atConst 0) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (cat (atVar c) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
    exact ⟨p2, (Or.inl ⟨(Nat.le_antisymm p3 (Nat.zero_le (((C + c) + e) + g))), ⟨p4, ⟨hs1.2.2, (Or.inl p5)⟩⟩⟩)⟩
  · intro hs1
    refine Or.elim hs1.2 ?_ ?_
    · intro hs2
      have p3 : 1 ≤ ((e + f) + g) :=
        (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs2.2.1) (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g))) 0 (cat (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (atConst 1) (left (left (left rfl)))) (cat (atConst 0) (atConst 0) rfl) (left (left (left rfl)))) (cat (cat (cat (atConst 1) (atVar e) (right rfl)) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
      have p4 : (0 + 1) ≤ (((C + c) + e) + g) :=
        (show (0 + 1) ≤ (((C + c) + e) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le c)) (Nat.add_le_add hs2.2.1 (Nat.add_le_add (Nat.zero_le C) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 1) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (cat (atConst 0) (atConst 1) rfl) (atVar c) (right rfl)) (cat (atVar e) (cat (atVar C) (atVar g) (left (right rfl))) (right (left (right rfl)))) (right (left (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      have p5 : (g + 1) ≤ 1 :=
        (show (g + 1) ≤ 1 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs2.1) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (atVar g) (atVar z) (left (right rfl))) (cat (cat (atConst 1) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (cat (atVar g) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
      refine Or.elim hs2.2.2.1 ?_ ?_
      · intro hs6
        refine Or.elim hs2.2.2.2.1 ?_ ?_
        · intro hs7
          refine Or.elim hs2.2.2.2.2 ?_ ?_
          · intro hs8
            exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inl ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (g + z))), ⟨hs2.2.1, ⟨(Or.inl hs6), ⟨(Or.inl hs6), (Or.inl hs8)⟩⟩⟩⟩)⟩)⟩
          · intro hs8
            exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inl ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (g + z))), ⟨hs2.2.1, ⟨(Or.inl hs6), ⟨(Or.inl hs6), (Or.inr hs8)⟩⟩⟩⟩)⟩)⟩
        · intro hs7
          exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inl ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (g + z))), ⟨hs2.2.1, ⟨(Or.inl hs6), ⟨(Or.inl hs6), (Or.inr hs7)⟩⟩⟩⟩)⟩)⟩
      · intro hs6
        refine Or.elim hs2.2.2.2.1 ?_ ?_
        · intro hs7
          refine Or.elim hs2.2.2.2.2 ?_ ?_
          · intro hs8
            exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inl ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (g + z))), ⟨hs2.2.1, ⟨(Or.inl hs7), ⟨(Or.inl hs7), (Or.inl hs8)⟩⟩⟩⟩)⟩)⟩
          · intro hs8
            exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inl ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (g + z))), ⟨hs2.2.1, ⟨(Or.inl hs7), ⟨(Or.inl hs7), (Or.inr hs8)⟩⟩⟩⟩)⟩)⟩
        · intro hs7
          exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inl ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (g + z))), ⟨hs2.2.1, ⟨(Or.inr hs6), ⟨(Or.inr hs7), (Or.inr hs7)⟩⟩⟩⟩)⟩)⟩
    · intro hs2
      have p3 : 1 ≤ ((e + f) + g) :=
        (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le e)) (Nat.add_le_add (Nat.zero_le f) hs2.2.1)) 0 (cat (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (atConst 0) (left (left (left rfl)))) (cat (atConst 0) (atConst 1) rfl) (left (left (left rfl)))) (cat (cat (cat (atConst 1) (atVar e) (right rfl)) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
      have p4 : (0 + 1) ≤ (((C + c) + e) + g) :=
        (show (0 + 1) ≤ (((C + c) + e) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le c)) (Nat.add_le_add (Nat.zero_le e) (Nat.add_le_add hs2.2.1 (Nat.zero_le C)))) 0 (cat (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 1) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (cat (atConst 0) (atConst 1) rfl) (atVar c) (right rfl)) (cat (atVar e) (cat (atVar g) (atVar C) (right (left rfl))) (right (left (right rfl)))) (right (left (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      have p5 : (0 + 1) ≤ (g + z) :=
        (show (0 + 1) ≤ (g + z) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs2.2.1 (Nat.zero_le z))) 0 (cat (cat (cat (atVar g) (atVar z) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atConst 1) (atConst 0) rfl) (left (left rfl))) (cat (cat (cat (atConst 0) (atConst 1) rfl) (cat (atVar g) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
      refine Or.elim hs2.2.2.1 ?_ ?_
      · intro hs6
        refine Or.elim hs2.2.2.2 ?_ ?_
        · intro hs7
          exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inr ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (u + d))), ⟨hs2.2.1, ⟨(Or.inl hs6), (Or.inl hs7)⟩⟩⟩)⟩)⟩
        · intro hs7
          exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inr ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (u + d))), ⟨hs2.2.1, ⟨(Or.inl hs6), (Or.inr hs7)⟩⟩⟩)⟩)⟩
      · intro hs6
        refine Or.elim hs2.2.2.2 ?_ ?_
        · intro hs7
          exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inr ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (u + d))), ⟨hs2.2.1, ⟨(Or.inr hs6), (Or.inl hs7)⟩⟩⟩)⟩)⟩
        · intro hs7
          exact ⟨p3, (Or.inr ⟨(Nat.le_antisymm (eqL hs1.1) (Nat.zero_le (C + B))), (Or.inr ⟨(Nat.le_antisymm (eqL hs2.1) (Nat.zero_le (u + d))), ⟨hs2.2.1, ⟨(Or.inr hs6), (Or.inr hs7)⟩⟩⟩)⟩)⟩

#print axioms targetCase

theorem midCase (l : Bag) (hyp : Mid l) :
    (((l.e + l.g) ≤ 0) ∧ ((((((((l.C + l.c) + l.e) + l.f) + l.g) = 0) ∧ (l.d = 1)) ∧ (((l.e + l.f) + l.g) ≤ 0)) ∨ ((((((((l.B + l.C) + l.c) + l.e) + l.g) = 0) ∧ ((1 ≤ l.f) ∧ (l.d ≤ 1))) ∨ (((l.C + l.B) = 0) ∧ ((((l.g + l.z) = 0) ∧ ((1 ≤ l.e) ∧ (((l.c ≤ 0) ∨ (l.d ≤ 0)) ∧ (((l.c ≤ 0) ∨ (l.f ≤ 0)) ∧ ((l.u ≤ 0) ∨ (l.f ≤ 0)))))) ∨ (((l.u + l.d) = 0) ∧ ((1 ≤ l.g) ∧ (((l.z ≤ 0) ∨ (l.e ≤ 0)) ∧ ((l.c ≤ 0) ∨ (l.f ≤ 0)))))))) ∧ (1 ≤ ((l.e + l.f) + l.g))))) := by
  let o := l.o
  let a := l.a
  let w := l.w
  let x := l.x
  let A := l.A
  let b := l.b
  let B := l.B
  let C := l.C
  let z := l.z
  let c := l.c
  let e := l.e
  let u := l.u
  let d := l.d
  let f := l.f
  let g := l.g
  have p1 : (e + g) ≤ 0 :=
    (show (e + g) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le C)) (Nat.add_le_add (Nat.zero_le c) bad0)) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
  have p2 : (e + 1) ≤ 1 :=
    (show (e + 1) ≤ 1 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le C)) (Nat.add_le_add (Nat.zero_le c) (Nat.add_le_add bad0 (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (cat (atConst 1) (atConst 1) rfl) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (cat (atVar e) (atConst 1) (left rfl)) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
  have p3 : (g + 1) ≤ 1 :=
    (show (g + 1) ≤ 1 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le C)) (Nat.add_le_add (Nat.zero_le c) (Nat.add_le_add (Nat.zero_le e) bad0))) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (cat (atConst 1) (atConst 1) rfl) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (atVar e) (cat (atVar g) (atConst 1) (left rfl)) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
  refine Or.elim hyp.2.2.2 ?_ ?_
  · intro hs4
    have p5 : ((((B + C) + c) + e) + g) ≤ 0 :=
      (show ((((B + C) + c) + e) + g) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add hs4 bad0)) 0 (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (atVar B) (cat (atConst 0) (atConst 1) rfl) (left rfl)) (right (left (left (left (left rfl)))))) (cat (cat (atConst 0) (cat (atConst 0) (cat (cat (cat (cat (atVar B) (atVar C) (left (right rfl))) (atVar c) (left (left (right rfl)))) (atVar e) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (right (right (right (right (right rfl)))))) (right (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
    have p6 : (C + B) ≤ 0 :=
      (show (C + B) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add hs4 bad0)) (Nat.add_le_add (Nat.zero_le c) (Nat.add_le_add (Nat.zero_le e) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (atVar B) (cat (atConst 0) (atConst 1) rfl) (left rfl)) (right (left (left (left (left rfl)))))) (cat (atConst 0) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (cat (atConst 0) (cat (atVar C) (atVar B) (right (left rfl))) (right (right rfl))) (right (right rfl))) (cat (atVar c) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
    refine altLe ((((C + c) + e) + f) + g) 0 ?_ ?_
    · intro hs7
      have p8 : 1 ≤ d :=
        (show 1 ≤ d from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs7 bad0) (Nat.add_le_add hyp.2.1 (eqR hyp.1))) 0 (cat (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar f) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (cat (atVar d) (atConst 1) (left rfl)) (left (left (right (left (left (left rfl))))))) (cat (atConst 1) (atConst 0) rfl) (left (left (left (left (left (left rfl))))))) (cat (cat (cat (atConst 0) (atConst 1) rfl) (cat (cat (atVar d) (atVar f) (left (right rfl))) (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (right (right (left (right (left (right rfl))))))) (right (right (right (right (right (right rfl))))))) (atConst 1) (left (left (left (left (left (left rfl))))))))))
      have p9 : ((e + f) + g) ≤ 0 :=
        (show ((e + f) + g) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs7 bad0) (Nat.add_le_add (Nat.zero_le C) (Nat.zero_le c))) 0 (cat (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar f) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (cat (atConst 0) (atConst 1) rfl) (left (left (left (left (left rfl)))))) (cat (atConst 0) (atConst 0) rfl) (left (left (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (right (right (right rfl)))) (cat (atVar C) (atVar c) (left (right rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      exact ⟨p1, (Or.inl ⟨⟨(Nat.le_antisymm hs7 (Nat.zero_le ((((C + c) + e) + f) + g))), (Nat.le_antisymm hyp.2.2.1 p8)⟩, p9⟩)⟩
    · intro hs7
      have p8 : 1 ≤ f :=
        (show 1 ≤ f from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add bad0 hs7)) 0 (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (cat (atVar f) (atConst 1) (left rfl)) (cat (atConst 0) (atConst 1) rfl) (left rfl)) (left (left (left (right (left rfl)))))) (cat (cat (atConst 0) (cat (atConst 1) (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar f) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (right (right (right (right (right rfl)))))) (right (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p9 : 1 ≤ ((e + f) + g) :=
        (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) bad0) (Nat.add_le_add hs7 (Nat.add_le_add (Nat.zero_le e) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (left (both (right (both rfl)))))) (cat (cat (atConst 0) (atConst 1) rfl) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (atConst 1) rfl) (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar f) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (cat (atVar e) (atVar g) (left (right rfl))) (left (left (both (left (both rfl)))))) (right (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      exact ⟨p1, (Or.inr ⟨(Or.inl ⟨(Nat.le_antisymm p5 (Nat.zero_le ((((B + C) + c) + e) + g))), ⟨p8, hyp.2.2.1⟩⟩), p9⟩)⟩
  · intro hs4
    have p5 : ((((C + c) + e) + f) + g) ≤ 0 :=
      (show ((((C + c) + e) + f) + g) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add hs4 bad0)) 0 (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (atVar f) (cat (atConst 0) (atConst 1) rfl) (left rfl)) (left (left (left (right (left rfl)))))) (cat (cat (atConst 0) (cat (atConst 0) (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar f) (left (left (left (right rfl))))) (atVar g) (left (left (left (left (right rfl)))))) (right (right (right (right (right rfl)))))) (right (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
    have p6 : 1 ≤ d :=
      (show 1 ≤ d from contra (fun bad0 => (oppose (Nat.add_le_add hs4 (Nat.add_le_add bad0 hyp.2.1)) 0 (cat (atVar f) (cat (cat (atVar d) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atConst 0) (cat (atConst 1) (cat (atVar d) (atVar f) (left (right rfl))) (right (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
    have p7 : ((e + f) + g) ≤ 0 :=
      (show ((e + f) + g) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs4 (eqL hyp.1)) (Nat.add_le_add (Nat.zero_le C) (Nat.add_le_add (Nat.zero_le c) bad0))) 0 (cat (cat (atVar f) (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (right (right (right (left (right rfl)))))) (cat (atConst 0) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) rfl) (left (left (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (atConst 0) rfl) (cat (atVar C) (cat (atVar c) (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (left (right (right (right rfl))))) (left (right (right (right (right rfl)))))) (right (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
    exact ⟨p1, (Or.inl ⟨⟨(Nat.le_antisymm p5 (Nat.zero_le ((((C + c) + e) + f) + g))), (Nat.le_antisymm hyp.2.2.1 p6)⟩, p7⟩)⟩

#print axioms midCase

theorem endCase (l : Bag) (hyp : EndDF l) :
    ((1 ≤ (((l.d + l.e) + l.f) + l.g)) ∧ (((l.e + l.g) ≤ 0) ∧ (((l.B = 0) ∨ (l.c = 0)) ∧ (((l.B = 0) ∨ (l.e = 0)) ∧ (((l.B = 0) ∨ (l.g = 0)) ∧ (((l.z = 0) ∨ (l.e = 0)) ∧ (((l.z = 0) ∨ (l.u = 0)) ∧ (((l.z = 0) ∨ (l.d = 0)) ∧ (((l.c = 0) ∨ (l.d = 0)) ∧ (((l.c = 0) ∨ (l.f = 0)) ∧ (((l.C = 0) ∨ (l.e = 0)) ∧ (((l.C = 0) ∨ (l.d = 0)) ∧ (((l.C = 0) ∨ (l.f = 0)) ∧ (((l.C = 0) ∨ (l.g = 0)) ∧ (((l.u = 0) ∨ (l.f = 0)) ∧ (((l.u = 0) ∨ (l.g = 0)) ∧ ((l.d = 0) ∨ (l.g = 0)))))))))))))))))) := by
  let o := l.o
  let a := l.a
  let w := l.w
  let x := l.x
  let A := l.A
  let b := l.b
  let B := l.B
  let C := l.C
  let z := l.z
  let c := l.c
  let e := l.e
  let u := l.u
  let d := l.d
  let f := l.f
  let g := l.g
  have p1 : 1 ≤ (((d + e) + f) + g) :=
    (show 1 ≤ (((d + e) + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.1) (Nat.add_le_add (Nat.zero_le e) (Nat.zero_le g))) 0 (cat (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atConst 0) (atConst 0) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 1) (cat (atVar d) (atVar f) (left (right rfl))) (right (right rfl))) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
  have p2 : (e + g) ≤ 0 :=
    (show (e + g) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le C)) (Nat.add_le_add (Nat.zero_le c) bad0)) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
  have p3 : c ≤ 0 :=
    (show c ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le C)) (Nat.add_le_add bad0 (Nat.add_le_add (Nat.zero_le e) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (cat (atConst 0) (atConst 1) rfl) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
  have p4 : e ≤ 0 :=
    (show e ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le C)) (Nat.add_le_add (Nat.zero_le c) (Nat.add_le_add bad0 (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
  have p5 : g ≤ 0 :=
    (show g ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) (Nat.zero_le C)) (Nat.add_le_add (Nat.zero_le c) (Nat.add_le_add (Nat.zero_le e) bad0))) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
  refine Or.elim hyp.2.2.1 ?_ ?_
  · intro hs6
    refine Or.elim hyp.2.2.2 ?_ ?_
    · intro hs7
      exact False.elim (oppose (Nat.add_le_add hs7 (Nat.add_le_add hs6 hyp.2.1)) 0 (cat (atVar f) (cat (atVar d) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atConst 0) (cat (atConst 0) (cat (atVar d) (atVar f) (left (right rfl))) (right (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))
    · intro hs7
      have p8 : C ≤ 0 :=
        (show C ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) bad0) (Nat.add_le_add (Nat.zero_le c) (Nat.add_le_add (Nat.zero_le e) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (atConst 0) (atConst 1) rfl) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      exact ⟨p1, ⟨p2, ⟨(Or.inr (Nat.le_antisymm p3 (Nat.zero_le c))), ⟨(Or.inr (Nat.le_antisymm p4 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le g))), ⟨(Or.inr (Nat.le_antisymm p4 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm hs7 (Nat.zero_le u))), ⟨(Or.inr (Nat.le_antisymm hs6 (Nat.zero_le d))), ⟨(Or.inl (Nat.le_antisymm p3 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p3 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm hs7 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm hs7 (Nat.zero_le u))), (Or.inl (Nat.le_antisymm hs6 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · intro hs6
    have p7 : C ≤ 0 :=
      (show C ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL hyp.1) bad0) (Nat.add_le_add (Nat.zero_le c) (Nat.add_le_add (Nat.zero_le e) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (atVar C) (atVar c) (left (right rfl))) (atVar e) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (cat (atConst 0) (atConst 1) rfl) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar c) (cat (atVar e) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    refine Or.elim hyp.2.2.2 ?_ ?_
    · intro hs8
      have p9 : (0 + 1) ≤ d :=
        (show (0 + 1) ≤ d from contra (fun bad0 => (oppose (Nat.add_le_add hs8 (Nat.add_le_add bad0 hyp.2.1)) 0 (cat (atVar f) (cat (cat (atVar d) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atConst 0) (cat (cat (atConst 0) (atConst 1) rfl) (cat (atVar d) (atVar f) (left (right rfl))) (right (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
      exact ⟨p1, ⟨p2, ⟨(Or.inr (Nat.le_antisymm p3 (Nat.zero_le c))), ⟨(Or.inr (Nat.le_antisymm p4 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le g))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p3 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p3 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le C))), ⟨(Or.inr (Nat.le_antisymm hs8 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le g))), (Or.inr (Nat.le_antisymm p5 (Nat.zero_le g)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · intro hs8
      exact ⟨p1, ⟨p2, ⟨(Or.inr (Nat.le_antisymm p3 (Nat.zero_le c))), ⟨(Or.inr (Nat.le_antisymm p4 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p5 (Nat.zero_le g))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p3 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p3 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm hs8 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm hs8 (Nat.zero_le u))), (Or.inr (Nat.le_antisymm p5 (Nat.zero_le g)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#print axioms endCase

theorem tallCase (l : Bag) (hyp : Tall l) :
    ((1 ≤ (((l.d + l.e) + l.f) + l.g)) ∧ ((1 ≤ (l.e + l.g)) ∧ ((1 ≤ ((l.e + l.f) + l.g)) ∧ (((l.B = 0) ∨ (l.c = 0)) ∧ (((l.B = 0) ∨ (l.e = 0)) ∧ (((l.B = 0) ∨ (l.g = 0)) ∧ (((l.z = 0) ∨ (l.e = 0)) ∧ (((l.z = 0) ∨ (l.u = 0)) ∧ (((l.z = 0) ∨ (l.d = 0)) ∧ (((l.c = 0) ∨ (l.d = 0)) ∧ (((l.c = 0) ∨ (l.f = 0)) ∧ (((l.C = 0) ∨ (l.e = 0)) ∧ (((l.C = 0) ∨ (l.d = 0)) ∧ (((l.C = 0) ∨ (l.f = 0)) ∧ (((l.C = 0) ∨ (l.g = 0)) ∧ (((l.u = 0) ∨ (l.f = 0)) ∧ (((l.u = 0) ∨ (l.g = 0)) ∧ ((l.d = 0) ∨ (l.g = 0))))))))))))))))))) := by
  let o := l.o
  let a := l.a
  let w := l.w
  let x := l.x
  let A := l.A
  let b := l.b
  let B := l.B
  let C := l.C
  let z := l.z
  let c := l.c
  let e := l.e
  let u := l.u
  let d := l.d
  let f := l.f
  let g := l.g
  refine Or.elim hyp.2 ?_ ?_
  · intro hs1
    have p2 : 1 ≤ (((d + e) + f) + g) :=
      (show 1 ≤ (((d + e) + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le d)) (Nat.add_le_add hs1.2.1 (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g)))) 0 (cat (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 1) (cat (atConst 0) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 1) (atVar d) (right rfl)) (cat (atVar e) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    have p3 : 1 ≤ (e + g) :=
      (show 1 ≤ (e + g) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs1.2.1 (Nat.zero_le g))) 0 (cat (cat (cat (atVar e) (atVar g) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atConst 1) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 1) (cat (atVar e) (atVar g) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
    have p4 : 1 ≤ ((e + f) + g) :=
      (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs1.2.1) (Nat.add_le_add (Nat.zero_le f) (Nat.zero_le g))) 0 (cat (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (atConst 1) (left (left (left rfl)))) (cat (atConst 0) (atConst 0) rfl) (left (left (left rfl)))) (cat (cat (cat (atConst 1) (atVar e) (right rfl)) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
    have p5 : B ≤ 0 :=
      (show B ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add bad0 (Nat.zero_le C))) 0 (cat (cat (atVar C) (atVar B) (right (left rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
    have p6 : z ≤ 0 :=
      (show z ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add (Nat.zero_le g) bad0)) 0 (cat (cat (atVar g) (atVar z) (left (right rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar g) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
    refine Or.elim hs1.2.2.1 ?_ ?_
    · intro hs7
      have p8 : C ≤ 0 :=
        (show C ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add (Nat.zero_le B) bad0)) 0 (cat (cat (atVar C) (atVar B) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
      refine Or.elim hs1.2.2.2.1 ?_ ?_
      · intro hs9
        refine Or.elim hs1.2.2.2.2 ?_ ?_
        · intro hs10
          have p11 : g ≤ 0 :=
            (show g ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (atVar g) (atVar z) (left (right rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar g) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
          exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs7 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm hs7 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm hs10 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm hs10 (Nat.zero_le u))), (Or.inr (Nat.le_antisymm p11 (Nat.zero_le g)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        · intro hs10
          have p11 : g ≤ 0 :=
            (show g ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (atVar g) (atVar z) (left (right rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar g) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
          exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs7 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm hs7 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inr (Nat.le_antisymm hs10 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p11 (Nat.zero_le g))), (Or.inr (Nat.le_antisymm p11 (Nat.zero_le g)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · intro hs9
        have p10 : g ≤ 0 :=
          (show g ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (atVar g) (atVar z) (left (right rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar g) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs7 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm hs7 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p8 (Nat.zero_le C))), ⟨(Or.inr (Nat.le_antisymm hs9 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p10 (Nat.zero_le g))), (Or.inr (Nat.le_antisymm p10 (Nat.zero_le g)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · intro hs7
      refine Or.elim hs1.2.2.2.1 ?_ ?_
      · intro hs8
        have p9 : C ≤ 0 :=
          (show C ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add (Nat.zero_le B) bad0)) 0 (cat (cat (atVar C) (atVar B) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        refine Or.elim hs1.2.2.2.2 ?_ ?_
        · intro hs10
          exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs8 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm hs8 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm hs10 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm hs10 (Nat.zero_le u))), (Or.inl (Nat.le_antisymm hs7 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        · intro hs10
          have p11 : g ≤ 0 :=
            (show g ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (atVar g) (atVar z) (left (right rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar g) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
          exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs8 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm hs8 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inr (Nat.le_antisymm hs10 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p11 (Nat.zero_le g))), (Or.inl (Nat.le_antisymm hs7 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · intro hs8
        have p9 : C ≤ 0 :=
          (show C ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add (Nat.zero_le B) bad0)) 0 (cat (cat (atVar C) (atVar B) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        have p10 : g ≤ 0 :=
          (show g ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (atVar g) (atVar z) (left (right rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar g) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm p6 (Nat.zero_le z))), ⟨(Or.inr (Nat.le_antisymm hs7 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm hs8 (Nat.zero_le f))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inr (Nat.le_antisymm hs8 (Nat.zero_le f))), ⟨(Or.inr (Nat.le_antisymm p10 (Nat.zero_le g))), (Or.inl (Nat.le_antisymm hs7 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · intro hs1
    have p2 : 1 ≤ (((d + e) + f) + g) :=
      (show 1 ≤ (((d + e) + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le e)) (Nat.add_le_add (Nat.zero_le f) (Nat.add_le_add hs1.2.1 (Nat.zero_le d)))) 0 (cat (cat (cat (cat (cat (cat (atVar d) (atVar e) (left (right rfl))) (atVar f) (left (left (right rfl)))) (atVar g) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atConst 0) (left (left (left (left rfl))))) (cat (atConst 0) (cat (atConst 1) (atConst 0) rfl) rfl) (left (left (left (left rfl))))) (cat (cat (cat (atConst 1) (atVar e) (right rfl)) (cat (atVar f) (cat (atVar g) (atVar d) (right (left rfl))) (right (left (right rfl)))) (right (left (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    have p3 : 1 ≤ (e + g) :=
      (show 1 ≤ (e + g) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (Nat.zero_le e) hs1.2.1)) 0 (cat (cat (cat (atVar e) (atVar g) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (cat (cat (atConst 1) (cat (atVar e) (atVar g) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
    have p4 : 1 ≤ ((e + f) + g) :=
      (show 1 ≤ ((e + f) + g) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.zero_le e)) (Nat.add_le_add (Nat.zero_le f) hs1.2.1)) 0 (cat (cat (cat (cat (cat (atVar e) (atVar f) (left (right rfl))) (atVar g) (left (left (right rfl)))) (atConst 1) (left (left (left rfl)))) (atConst 0) (left (left (left rfl)))) (cat (atConst 0) (atConst 1) rfl) (left (left (left rfl)))) (cat (cat (cat (atConst 1) (atVar e) (right rfl)) (cat (atVar f) (atVar g) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
    have p5 : B ≤ 0 :=
      (show B ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add bad0 (Nat.zero_le C))) 0 (cat (cat (atVar C) (atVar B) (right (left rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
    refine Or.elim hs1.2.2.1 ?_ ?_
    · intro hs6
      have p7 : d ≤ 0 :=
        (show d ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (atVar u) (atVar d) (right (left rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar d) (atVar u) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
      refine Or.elim hs1.2.2.2 ?_ ?_
      · intro hs8
        have p9 : C ≤ 0 :=
          (show C ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add (Nat.zero_le B) bad0)) 0 (cat (cat (atVar C) (atVar B) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        have p10 : u ≤ 0 :=
          (show u ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add (Nat.zero_le d) bad0)) 0 (cat (cat (atVar u) (atVar d) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar d) (atVar u) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs8 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm hs8 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le u))), (Or.inl (Nat.le_antisymm p7 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · intro hs8
        have p9 : C ≤ 0 :=
          (show C ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add (Nat.zero_le B) bad0)) 0 (cat (cat (atVar C) (atVar B) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        have p10 : u ≤ 0 :=
          (show u ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add (Nat.zero_le d) bad0)) 0 (cat (cat (atVar u) (atVar d) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar d) (atVar u) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inl (Nat.le_antisymm hs6 (Nat.zero_le z))), ⟨(Or.inr (Nat.le_antisymm p7 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm hs8 (Nat.zero_le f))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p9 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le u))), (Or.inl (Nat.le_antisymm p7 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · intro hs6
      have p7 : u ≤ 0 :=
        (show u ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add (Nat.zero_le d) bad0)) 0 (cat (cat (atVar u) (atVar d) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar d) (atVar u) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
      have p8 : d ≤ 0 :=
        (show d ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hs1.1) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (atVar u) (atVar d) (right (left rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atConst 0) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar d) (atVar u) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
      refine Or.elim hs1.2.2.2 ?_ ?_
      · intro hs9
        have p10 : C ≤ 0 :=
          (show C ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add (Nat.zero_le B) bad0)) 0 (cat (cat (atVar C) (atVar B) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inr (Nat.le_antisymm hs6 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p7 (Nat.zero_le u))), ⟨(Or.inr (Nat.le_antisymm p8 (Nat.zero_le d))), ⟨(Or.inl (Nat.le_antisymm hs9 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm hs9 (Nat.zero_le c))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le u))), (Or.inl (Nat.le_antisymm p8 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · intro hs9
        have p10 : C ≤ 0 :=
          (show C ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL hyp.1) (Nat.add_le_add (Nat.zero_le B) bad0)) 0 (cat (cat (atVar C) (atVar B) (right (left rfl))) (cat (atConst 0) (cat (atConst 0) (atConst 1) rfl) rfl) (left (left rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar C) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        exact ⟨p2, ⟨p3, ⟨p4, ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inl (Nat.le_antisymm p5 (Nat.zero_le B))), ⟨(Or.inr (Nat.le_antisymm hs6 (Nat.zero_le e))), ⟨(Or.inr (Nat.le_antisymm p7 (Nat.zero_le u))), ⟨(Or.inr (Nat.le_antisymm p8 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm p8 (Nat.zero_le d))), ⟨(Or.inr (Nat.le_antisymm hs9 (Nat.zero_le f))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p10 (Nat.zero_le C))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le u))), ⟨(Or.inl (Nat.le_antisymm p7 (Nat.zero_le u))), (Or.inl (Nat.le_antisymm p8 (Nat.zero_le d)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#print axioms tallCase

end WidthFive
