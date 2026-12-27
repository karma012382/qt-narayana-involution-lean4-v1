import WidthFive.Domains

namespace WidthFive
open Cert
set_option linter.unusedVariables false
set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

theorem revMove2 (l : Bag) (hyp : Tiny2 l) :
    Tiny1 (r2 l) ∧ m2 (r2 l) = l := by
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
    have p2 : C ≤ c :=
      (show C ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (atVar C) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar C) (atVar c) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
    let v3 := (min C c)
    have h4 : (v3 = C) := Nat.min_eq_left p2
    let v5 := (C - v3)
    have h6 : ((v3 + v5) = C) := rejoin (eqL h4)
    have p7 : v3 ≤ c :=
      (show v3 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h4)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (atVar C) (atVar v3) (left (right rfl))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right (left rfl)))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atVar v3) (atVar c) (right (left rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
    let v8 := (c - v3)
    have h9 : ((v3 + v8) = c) := rejoin p7
    let y10 : Bag := ⟨o,a,w,x,A,b,B,v5,(z + v3),v8,e,(u + v3),d,f,g⟩
    have e11 : r2 l = y10 := by
      unfold r2
      exact rfl
    have p12 : v5 ≤ 0 :=
      (show v5 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h6) (Nat.add_le_add bad0 (eqR h4))) 0 (cat (cat (atVar v3) (atVar v5) (left (right rfl))) (cat (cat (atConst 0) (atConst 1) rfl) (atVar C) (right rfl)) (right (left (left rfl)))) (cat (cat (atVar C) (cat (atVar v5) (atVar v3) (right (left rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
    refine Or.elim hyp.2.2 ?_ ?_
    · intro hs13
      have p14 : (u + v3) ≤ 0 :=
        (show (u + v3) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h4)) (Nat.add_le_add hs13 bad0)) 0 (cat (cat (atVar C) (atVar v3) (left (right rfl))) (cat (atVar u) (cat (atConst 0) (atConst 1) rfl) (left rfl)) (left (right (left rfl)))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atConst 0) (cat (atVar u) (atVar v3) (left (right rfl))) (right (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
      have p15 : (u + v3) ≤ (z + v3) :=
        (show (u + v3) ≤ (z + v3) from contra (fun bad0 => (oppose (Nat.add_le_add hs13 (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (atVar u) (cat (cat (cat (atVar z) (atVar v3) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar u) (atVar v3) (left (right rfl))) (atVar z) (left (left (right rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
      let v16 := (min (u + v3) (z + v3))
      have h17 : (v16 = (u + v3)) := Nat.min_eq_left p15
      have p18 : v16 ≤ (z + v3) :=
        (show v16 ≤ (z + v3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs13 (eqL h17)) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (atVar u) (atVar v16) (left (right rfl))) (cat (cat (cat (atVar z) (atVar v3) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar u) (atVar v3) (left (right rfl))) (right (right rfl))) (cat (atVar v16) (atVar z) (left (right rfl))) (left (right (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      let v19 := ((z + v3) - v16)
      have h20 : ((v16 + v19) = (z + v3)) := rejoin p18
      let v21 := ((u + v3) - v16)
      have h22 : ((v16 + v21) = (u + v3)) := rejoin (eqL h17)
      let y23 : Bag := ⟨o,a,w,x,A,b,B,(v5 + v16),v19,(v8 + v16),e,v21,d,f,g⟩
      have e24 : m2 y10 = y23 := by
        unfold m2
        exact rfl
      have p25 : (v5 + v16) ≤ C :=
        (show (v5 + v16) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h6) hs13) (Nat.add_le_add (eqL h17) bad0)) 0 (cat (cat (cat (atVar v3) (atVar v5) (left (right rfl))) (atVar u) (right (left (left rfl)))) (cat (atVar v16) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar C) (atConst 0) (left rfl)) (cat (cat (atVar u) (atVar v3) (left (right rfl))) (cat (atVar v5) (atVar v16) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p26 : C ≤ (v5 + v16) :=
        (show C ≤ (v5 + v16) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h17)) (Nat.add_le_add (Nat.zero_le u) (eqR h6))) 0 (cat (cat (cat (cat (atVar v5) (atVar v16) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar u) (atVar v3) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar C) (right rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar C) (atVar v16) (left (right rfl))) (cat (atVar u) (cat (atVar v3) (atVar v5) (left (right rfl))) (left (right (right rfl)))) (left (right (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p27 : v19 ≤ z :=
        (show v19 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h20) bad0) (Nat.add_le_add (eqR h17) (Nat.zero_le u))) 0 (cat (cat (cat (atVar v16) (atVar v19) (left (right rfl))) (cat (atVar z) (atConst 1) (left rfl)) (left (left (right rfl)))) (cat (cat (atVar u) (atVar v3) (left (right rfl))) (atConst 0) (left (left rfl))) (right (left (left (right (left rfl)))))) (cat (cat (cat (cat (atVar z) (atVar v3) (right (left rfl))) (atVar v19) (right (left (left rfl)))) (cat (atVar v16) (atVar u) (right (left rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p28 : z ≤ v19 :=
        (show z ≤ v19 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs13 (eqL h17)) (Nat.add_le_add (eqR h20) bad0)) 0 (cat (cat (atVar u) (atVar v16) (left (right rfl))) (cat (cat (atVar z) (atVar v3) (right (left rfl))) (cat (atVar v19) (atConst 1) (left rfl)) (right (left (left rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar u) (atVar v3) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v16) (atVar v19) (left (right rfl))) (atVar z) (left (left (right rfl)))) (left (right (right (left (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p29 : (v8 + v16) ≤ c :=
        (show (v8 + v16) ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs13 (eqL h17)) (Nat.add_le_add bad0 (eqL h9))) 0 (cat (cat (atVar u) (atVar v16) (left (right rfl))) (cat (cat (atVar c) (atConst 1) (left rfl)) (cat (atVar v3) (atVar v8) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar u) (atVar v3) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v8) (atVar v16) (right (left rfl))) (atVar c) (right (left (left rfl)))) (right (left (right (left (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p30 : c ≤ (v8 + v16) :=
        (show c ≤ (v8 + v16) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h9) bad0) (Nat.add_le_add (eqR h17) (Nat.zero_le u))) 0 (cat (cat (atVar c) (cat (cat (atVar v8) (atVar v16) (right (left rfl))) (atConst 1) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar u) (atVar v3) (left (right rfl))) (atConst 0) (left (left rfl))) (left (right (left (right (left rfl)))))) (cat (cat (cat (cat (atVar v3) (atVar v8) (left (right rfl))) (atVar c) (right (left (left rfl)))) (cat (atVar v16) (atVar u) (right (left rfl))) (left (right (right (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p31 : v21 ≤ u :=
        (show v21 ≤ u from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h22) bad0) (Nat.add_le_add (eqR h17) (Nat.zero_le u))) 0 (cat (cat (cat (atVar v16) (atVar v21) (left (right rfl))) (cat (atVar u) (atConst 1) (left rfl)) (right (left (left rfl)))) (cat (cat (atVar u) (atVar v3) (left (right rfl))) (atConst 0) (left (left rfl))) (both (left (left (right rfl))))) (cat (cat (cat (cat (atVar u) (atVar v3) (left (right rfl))) (atVar v21) (left (right (left rfl)))) (cat (atVar v16) (atVar u) (right (left rfl))) (both (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      have p32 : u ≤ v21 :=
        (show u ≤ v21 from contra (fun bad0 => (oppose (Nat.add_le_add hs13 (Nat.add_le_add bad0 (Nat.zero_le v21))) 0 (cat (atVar u) (cat (cat (atVar v21) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar u) (atVar v21) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
      rw [e11,e24]
      exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inl p12), ⟨(Or.inl p12), (Or.inr (Or.inl p14))⟩⟩⟩,
          (extBag rfl rfl rfl rfl rfl rfl rfl (Nat.le_antisymm p25 p26) (Nat.le_antisymm p27 p28) (Nat.le_antisymm p29 p30) rfl (Nat.le_antisymm p31 p32) rfl rfl rfl)⟩
    · intro hs13
      have p14 : (z + v3) ≤ 0 :=
        (show (z + v3) ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h4)) (Nat.add_le_add hs13 bad0)) 0 (cat (cat (atVar C) (atVar v3) (left (right rfl))) (cat (atVar z) (cat (atConst 0) (atConst 1) rfl) (left rfl)) (left (left (right rfl)))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (atConst 0) (cat (atVar z) (atVar v3) (right (left rfl))) (right (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
      have p15 : (z + v3) ≤ (u + v3) :=
        (show (z + v3) ≤ (u + v3) from contra (fun bad0 => (oppose (Nat.add_le_add hs13 (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (atVar z) (cat (cat (cat (atVar u) (atVar v3) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (right (left rfl)))) (cat (cat (atConst 0) (cat (cat (atVar z) (atVar v3) (right (left rfl))) (atVar u) (right (left (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
      let v16 := (min (u + v3) (z + v3))
      have h17 : (v16 = (z + v3)) := minR p15
      let v18 := ((z + v3) - v16)
      have h19 : ((v16 + v18) = (z + v3)) := rejoin (eqL h17)
      have p20 : v16 ≤ (u + v3) :=
        (show v16 ≤ (u + v3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs13 (eqL h17)) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (atVar z) (atVar v16) (right (left rfl))) (cat (cat (cat (atVar u) (atVar v3) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atConst 0) (cat (atVar z) (atVar v3) (right (left rfl))) (right (right rfl))) (cat (atVar v16) (atVar u) (right (left rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
      let v21 := ((u + v3) - v16)
      have h22 : ((v16 + v21) = (u + v3)) := rejoin p20
      let y23 : Bag := ⟨o,a,w,x,A,b,B,(v5 + v16),v18,(v8 + v16),e,v21,d,f,g⟩
      have e24 : m2 y10 = y23 := by
        unfold m2
        exact rfl
      have p25 : (v5 + v16) ≤ C :=
        (show (v5 + v16) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs13 (eqL h6)) (Nat.add_le_add (eqL h17) bad0)) 0 (cat (cat (atVar z) (cat (atVar v3) (atVar v5) (left (right rfl))) (right (right (left rfl)))) (cat (atVar v16) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (cat (atVar z) (atVar v3) (right (left rfl))) (cat (atVar v5) (atVar v16) (right (left rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p26 : C ≤ (v5 + v16) :=
        (show C ≤ (v5 + v16) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h17)) (Nat.add_le_add (Nat.zero_le z) (eqR h6))) 0 (cat (cat (cat (cat (atVar v5) (atVar v16) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar z) (atVar v3) (right (left rfl))) (left (right (left (right rfl))))) (cat (atConst 0) (atVar C) (right rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar C) (atVar v16) (left (right rfl))) (cat (atVar z) (cat (atVar v3) (atVar v5) (left (right rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p27 : v18 ≤ z :=
        (show v18 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h4)) (Nat.add_le_add (eqL h19) (Nat.add_le_add bad0 (Nat.zero_le v16)))) 0 (cat (cat (atVar C) (atVar v3) (left (right rfl))) (cat (cat (atVar v16) (atVar v18) (left (right rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (right rfl)))) (left (right (right (left (right rfl)))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (cat (atVar z) (atVar v3) (right (left rfl))) (cat (atVar v18) (atVar v16) (right (left rfl))) (right (right (left (left rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p28 : z ≤ v18 :=
        (show z ≤ v18 from contra (fun bad0 => (oppose (Nat.add_le_add hs13 (Nat.add_le_add bad0 (Nat.zero_le v18))) 0 (cat (atVar z) (cat (cat (atVar v18) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left rfl))) (cat (cat (atConst 0) (cat (atVar z) (atVar v18) (right (left rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
      have p29 : (v8 + v16) ≤ c :=
        (show (v8 + v16) ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs13 (eqL h9)) (Nat.add_le_add (eqL h17) bad0)) 0 (cat (cat (atVar z) (cat (atVar v3) (atVar v8) (left (right rfl))) (right (right (left rfl)))) (cat (atVar v16) (cat (atVar c) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (atVar c) (right rfl)) (cat (cat (atVar z) (atVar v3) (right (left rfl))) (cat (atVar v8) (atVar v16) (right (left rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p30 : c ≤ (v8 + v16) :=
        (show c ≤ (v8 + v16) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h4)) (Nat.add_le_add (eqR h9) (Nat.add_le_add bad0 (Nat.zero_le v16)))) 0 (cat (cat (atVar C) (atVar v3) (left (right rfl))) (cat (atVar c) (cat (cat (cat (atVar v8) (atVar v16) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (left (right (right (left (right rfl)))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (cat (atVar v3) (atVar v8) (left (right rfl))) (cat (atVar c) (atVar v16) (left (right rfl))) (right (right (left (left rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p31 : v21 ≤ u :=
        (show v21 ≤ u from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h4)) (Nat.add_le_add (eqL h22) (Nat.add_le_add bad0 (Nat.zero_le v16)))) 0 (cat (cat (atVar C) (atVar v3) (left (right rfl))) (cat (cat (atVar v16) (atVar v21) (left (right rfl))) (cat (cat (atVar u) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (cat (atVar u) (atVar v3) (left (right rfl))) (cat (atVar v21) (atVar v16) (right (left rfl))) (left (right (right (left rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      have p32 : u ≤ v21 :=
        (show u ≤ v21 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs13 (eqL h17)) (Nat.add_le_add (eqR h22) bad0)) 0 (cat (cat (atVar z) (atVar v16) (right (left rfl))) (cat (cat (atVar u) (atVar v3) (left (right rfl))) (cat (atVar v21) (atConst 1) (left rfl)) (left (right (left rfl)))) (right (left (right (right (left rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar z) (atVar v3) (right (left rfl))) (right (right rfl))) (cat (cat (atVar v16) (atVar v21) (left (right rfl))) (atVar u) (right (left (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
      rw [e11,e24]
      exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inl p12), ⟨(Or.inl p12), (Or.inr (Or.inr p14))⟩⟩⟩,
          (extBag rfl rfl rfl rfl rfl rfl rfl (Nat.le_antisymm p25 p26) (Nat.le_antisymm p27 p28) (Nat.le_antisymm p29 p30) rfl (Nat.le_antisymm p31 p32) rfl rfl rfl)⟩
  · intro hs1
    refine Or.elim hyp.2.2 ?_ ?_
    · intro hs2
      refine altLe C c ?_ ?_
      · intro hs3
        let v4 := (min C c)
        have h5 : (v4 = C) := Nat.min_eq_left hs3
        let v6 := (C - v4)
        have h7 : ((v4 + v6) = C) := rejoin (eqL h5)
        have p8 : v4 ≤ c :=
          (show v4 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h5))) 0 (cat (cat (atVar c) (atConst 1) (left rfl)) (cat (atVar C) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar v4) (cat (atVar c) (atVar C) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v9 := (c - v4)
        have h10 : ((v4 + v9) = c) := rejoin p8
        let y11 : Bag := ⟨o,a,w,x,A,b,B,v6,(z + v4),v9,e,(u + v4),d,f,g⟩
        have e12 : r2 l = y11 := by
          unfold r2
          exact rfl
        have p13 : v6 ≤ 0 :=
          (show v6 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h5) (Nat.add_le_add (eqL h7) bad0)) 0 (cat (atVar C) (cat (cat (atVar v4) (atVar v6) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v4) (cat (atVar C) (atVar v6) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p14 : (u + v4) ≤ (z + v4) :=
          (show (u + v4) ≤ (z + v4) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (atVar u) (cat (cat (cat (atVar z) (atVar v4) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar u) (atVar v4) (left (right rfl))) (atVar z) (left (left (right rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v15 := (min (u + v4) (z + v4))
        have h16 : (v15 = (u + v4)) := Nat.min_eq_left p14
        have p17 : v15 ≤ (z + v4) :=
          (show v15 ≤ (z + v4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h16)) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (atVar u) (atVar v15) (left (right rfl))) (cat (cat (cat (atVar z) (atVar v4) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar u) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (atVar v15) (atVar z) (left (right rfl))) (left (right (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v18 := ((z + v4) - v15)
        have h19 : ((v15 + v18) = (z + v4)) := rejoin p17
        let v20 := ((u + v4) - v15)
        have h21 : ((v15 + v20) = (u + v4)) := rejoin (eqL h16)
        let y22 : Bag := ⟨o,a,w,x,A,b,B,(v6 + v15),v18,(v9 + v15),e,v20,d,f,g⟩
        have e23 : m2 y11 = y22 := by
          unfold m2
          exact rfl
        have p24 : (v6 + v15) ≤ C :=
          (show (v6 + v15) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h7) hs2) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v6) (left (right rfl))) (atVar u) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar C) (atConst 0) (left rfl)) (cat (cat (atVar u) (atVar v4) (left (right rfl))) (cat (atVar v6) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p25 : C ≤ (v6 + v15) :=
          (show C ≤ (v6 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h16)) (Nat.add_le_add (Nat.zero_le u) (eqR h7))) 0 (cat (cat (cat (cat (atVar v6) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar u) (atVar v4) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar C) (right rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar C) (atVar v15) (left (right rfl))) (cat (atVar u) (cat (atVar v4) (atVar v6) (left (right rfl))) (left (right (right rfl)))) (left (right (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p26 : v18 ≤ z :=
          (show v18 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h19)) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (cat (atVar u) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v18) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (left (left (right rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar z) (atVar v4) (right (left rfl))) (left (right (right rfl)))) (cat (atVar v18) (atVar u) (right (left rfl))) (right (left (right (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p27 : z ≤ v18 :=
          (show z ≤ v18 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h16)) (Nat.add_le_add (eqR h19) bad0)) 0 (cat (cat (atVar u) (atVar v15) (left (right rfl))) (cat (cat (atVar z) (atVar v4) (right (left rfl))) (cat (atVar v18) (atConst 1) (left rfl)) (right (left (left rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar u) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v15) (atVar v18) (left (right rfl))) (atVar z) (left (left (right rfl)))) (left (right (right (left (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p28 : (v9 + v15) ≤ c :=
          (show (v9 + v15) ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h10) hs2) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v9) (left (right rfl))) (atVar u) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar c) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar c) (atConst 0) (left rfl)) (cat (cat (atVar u) (atVar v4) (left (right rfl))) (cat (atVar v9) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p29 : c ≤ (v9 + v15) :=
          (show c ≤ (v9 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqR h10)) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (cat (atVar u) (atVar v4) (left (right rfl))) (atVar c) (right (left (left rfl)))) (cat (cat (cat (atVar v9) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (left (right rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar v4) (atVar v9) (left (right rfl))) (left (right (right rfl)))) (cat (atVar c) (atVar u) (left (right rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p30 : v20 ≤ u :=
          (show v20 ≤ u from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h21)) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (cat (atVar u) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v20) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar u) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v15) (cat (atVar u) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v20) (atVar u) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p31 : u ≤ v20 :=
          (show u ≤ v20 from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 (Nat.zero_le v20))) 0 (cat (atVar u) (cat (cat (atVar v20) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar u) (atVar v20) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        rw [e12,e23]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inl p13), ⟨(Or.inl p13), (Or.inl hs1)⟩⟩⟩,
            (extBag rfl rfl rfl rfl rfl rfl rfl (Nat.le_antisymm p24 p25) (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) rfl (Nat.le_antisymm p30 p31) rfl rfl rfl)⟩
      · intro hs3
        have p4 : c ≤ C :=
          (show c ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (atVar c) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar c) (atVar C) (right (left rfl))) (atConst 2) (left (left rfl))))))
        let v5 := (min C c)
        have h6 : (v5 = c) := minR p4
        have p7 : v5 ≤ C :=
          (show v5 ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h6))) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (cat (atVar c) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar C) (atVar c) (left (right rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        let v8 := (C - v5)
        have h9 : ((v5 + v8) = C) := rejoin p7
        let v10 := (c - v5)
        have h11 : ((v5 + v10) = c) := rejoin (eqL h6)
        let y12 : Bag := ⟨o,a,w,x,A,b,B,v8,(z + v5),v10,e,(u + v5),d,f,g⟩
        have e13 : r2 l = y12 := by
          unfold r2
          exact rfl
        have p14 : (0 + 1) ≤ v8 :=
          (show (0 + 1) ≤ v8 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h9)) (Nat.add_le_add hs3 (eqL h6))) 0 (cat (cat (cat (atVar v8) (atConst 1) (left rfl)) (atVar C) (right (left rfl))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (atConst 0) (atConst 1) rfl) (cat (atVar v5) (atVar v8) (left (right rfl))) (right (right rfl))) (cat (atVar C) (atVar c) (left (right rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p15 : v10 ≤ 0 :=
          (show v10 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h6) (Nat.add_le_add (eqL h11) bad0)) 0 (cat (atVar c) (cat (cat (atVar v5) (atVar v10) (right (left rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar c) (atVar v10) (left (right rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p16 : (u + v5) ≤ (z + v5) :=
          (show (u + v5) ≤ (z + v5) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (atVar u) (cat (cat (cat (atVar z) (atVar v5) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar u) (atVar v5) (left (right rfl))) (atVar z) (left (left (right rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v17 := (min (u + v5) (z + v5))
        have h18 : (v17 = (u + v5)) := Nat.min_eq_left p16
        have p19 : v17 ≤ (z + v5) :=
          (show v17 ≤ (z + v5) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h18)) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (atVar u) (atVar v17) (left (right rfl))) (cat (cat (cat (atVar z) (atVar v5) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar u) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar v17) (atVar z) (left (right rfl))) (left (right (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v20 := ((z + v5) - v17)
        have h21 : ((v17 + v20) = (z + v5)) := rejoin p19
        let v22 := ((u + v5) - v17)
        have h23 : ((v17 + v22) = (u + v5)) := rejoin (eqL h18)
        let y24 : Bag := ⟨o,a,w,x,A,b,B,(v8 + v17),v20,(v10 + v17),e,v22,d,f,g⟩
        have e25 : m2 y12 = y24 := by
          unfold m2
          exact rfl
        have p26 : (v8 + v17) ≤ C :=
          (show (v8 + v17) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h9) hs2) (Nat.add_le_add (eqL h18) bad0)) 0 (cat (cat (cat (atVar v5) (atVar v8) (left (right rfl))) (atVar u) (right (left (left rfl)))) (cat (atVar v17) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar C) (atConst 0) (left rfl)) (cat (cat (atVar u) (atVar v5) (left (right rfl))) (cat (atVar v8) (atVar v17) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p27 : C ≤ (v8 + v17) :=
          (show C ≤ (v8 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqR h9)) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (cat (atVar u) (atVar v5) (left (right rfl))) (atVar C) (right (left (left rfl)))) (cat (cat (cat (atVar v8) (atVar v17) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (left (right rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar v5) (atVar v8) (left (right rfl))) (left (right (right rfl)))) (cat (atVar C) (atVar u) (left (right rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p28 : v20 ≤ z :=
          (show v20 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h21)) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (cat (atVar u) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v20) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (left (left (right rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar z) (atVar v5) (right (left rfl))) (left (right (right rfl)))) (cat (atVar v20) (atVar u) (right (left rfl))) (right (left (right (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p29 : z ≤ v20 :=
          (show z ≤ v20 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h18)) (Nat.add_le_add (eqR h21) bad0)) 0 (cat (cat (atVar u) (atVar v17) (left (right rfl))) (cat (cat (atVar z) (atVar v5) (right (left rfl))) (cat (atVar v20) (atConst 1) (left rfl)) (right (left (left rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar u) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v17) (atVar v20) (left (right rfl))) (atVar z) (left (left (right rfl)))) (left (right (right (left (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p30 : (v10 + v17) ≤ c :=
          (show (v10 + v17) ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h18)) (Nat.add_le_add (eqL h11) bad0)) 0 (cat (cat (atVar u) (atVar v17) (left (right rfl))) (cat (cat (atVar v5) (atVar v10) (right (left rfl))) (cat (atVar c) (atConst 1) (left rfl)) (right (left (left rfl)))) (right (left (right (left (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar u) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar c) (cat (atVar v10) (atVar v17) (left (right rfl))) (left (right (right rfl)))) (right (left (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p31 : c ≤ (v10 + v17) :=
          (show c ≤ (v10 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h11)) (Nat.add_le_add (eqR h18) (Nat.zero_le u))) 0 (cat (cat (cat (cat (atVar v10) (atVar v17) (left (right rfl))) (atConst 1) (left (left rfl))) (atVar c) (right (left (left rfl)))) (cat (cat (atVar u) (atVar v5) (left (right rfl))) (atConst 0) (left (left rfl))) (left (right (left (left (right rfl)))))) (cat (cat (cat (atVar c) (cat (atVar v5) (atVar v10) (right (left rfl))) (left (right (right rfl)))) (cat (atVar v17) (atVar u) (right (left rfl))) (left (right (left (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p32 : v22 ≤ u :=
          (show v22 ≤ u from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h23)) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (cat (atVar u) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v22) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar u) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v17) (cat (atVar u) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v22) (atVar u) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p33 : u ≤ v22 :=
          (show u ≤ v22 from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 (Nat.zero_le v22))) 0 (cat (atVar u) (cat (cat (atVar v22) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar u) (atVar v22) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        rw [e13,e25]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inr hs1), ⟨(Or.inr p15), (Or.inl hs1)⟩⟩⟩,
            (extBag rfl rfl rfl rfl rfl rfl rfl (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) (Nat.le_antisymm p30 p31) rfl (Nat.le_antisymm p32 p33) rfl rfl rfl)⟩
    · intro hs2
      refine altLe C c ?_ ?_
      · intro hs3
        let v4 := (min C c)
        have h5 : (v4 = C) := Nat.min_eq_left hs3
        let v6 := (C - v4)
        have h7 : ((v4 + v6) = C) := rejoin (eqL h5)
        have p8 : v4 ≤ c :=
          (show v4 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h5))) 0 (cat (cat (atVar c) (atConst 1) (left rfl)) (cat (atVar C) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar v4) (cat (atVar c) (atVar C) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v9 := (c - v4)
        have h10 : ((v4 + v9) = c) := rejoin p8
        let y11 : Bag := ⟨o,a,w,x,A,b,B,v6,(z + v4),v9,e,(u + v4),d,f,g⟩
        have e12 : r2 l = y11 := by
          unfold r2
          exact rfl
        have p13 : v6 ≤ 0 :=
          (show v6 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h5) (Nat.add_le_add (eqL h7) bad0)) 0 (cat (atVar C) (cat (cat (atVar v4) (atVar v6) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v4) (cat (atVar C) (atVar v6) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p14 : (z + v4) ≤ (u + v4) :=
          (show (z + v4) ≤ (u + v4) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (atVar z) (cat (cat (cat (atVar u) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (right (left rfl)))) (cat (cat (atConst 0) (cat (cat (atVar z) (atVar v4) (right (left rfl))) (atVar u) (right (left (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v15 := (min (u + v4) (z + v4))
        have h16 : (v15 = (z + v4)) := minR p14
        let v17 := ((z + v4) - v15)
        have h18 : ((v15 + v17) = (z + v4)) := rejoin (eqL h16)
        have p19 : v15 ≤ (u + v4) :=
          (show v15 ≤ (u + v4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h16)) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (atVar z) (atVar v15) (right (left rfl))) (cat (cat (cat (atVar u) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atConst 0) (cat (atVar z) (atVar v4) (right (left rfl))) (right (right rfl))) (cat (atVar v15) (atVar u) (right (left rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v20 := ((u + v4) - v15)
        have h21 : ((v15 + v20) = (u + v4)) := rejoin p19
        let y22 : Bag := ⟨o,a,w,x,A,b,B,(v6 + v15),v17,(v9 + v15),e,v20,d,f,g⟩
        have e23 : m2 y11 = y22 := by
          unfold m2
          exact rfl
        have p24 : (v6 + v15) ≤ C :=
          (show (v6 + v15) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h7)) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (atVar z) (cat (atVar v4) (atVar v6) (left (right rfl))) (right (right (left rfl)))) (cat (atVar v15) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (cat (atVar z) (atVar v4) (right (left rfl))) (cat (atVar v6) (atVar v15) (right (left rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p25 : C ≤ (v6 + v15) :=
          (show C ≤ (v6 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h16)) (Nat.add_le_add (Nat.zero_le z) (eqR h7))) 0 (cat (cat (cat (cat (atVar v6) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar z) (atVar v4) (right (left rfl))) (left (right (left (right rfl))))) (cat (atConst 0) (atVar C) (right rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar C) (atVar v15) (left (right rfl))) (cat (atVar z) (cat (atVar v4) (atVar v6) (left (right rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p26 : v17 ≤ z :=
          (show v17 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h18)) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (cat (atVar z) (atVar v4) (right (left rfl))) (cat (atVar v15) (atVar v17) (left (right rfl))) (right (right (left (left rfl))))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (left (both rfl))))) (cat (cat (cat (atVar v15) (cat (atVar z) (atVar v4) (right (left rfl))) (left (right (right rfl)))) (cat (atVar v17) (atVar z) (left (right rfl))) (left (right (left (both rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p27 : z ≤ v17 :=
          (show z ≤ v17 from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 (Nat.zero_le v17))) 0 (cat (atVar z) (cat (cat (atVar v17) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left rfl))) (cat (cat (atConst 0) (cat (atVar z) (atVar v17) (right (left rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        have p28 : (v9 + v15) ≤ c :=
          (show (v9 + v15) ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h10)) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (atVar z) (cat (atVar v4) (atVar v9) (left (right rfl))) (right (right (left rfl)))) (cat (atVar v15) (cat (atVar c) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (atVar c) (right rfl)) (cat (cat (atVar z) (atVar v4) (right (left rfl))) (cat (atVar v9) (atVar v15) (right (left rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p29 : c ≤ (v9 + v15) :=
          (show c ≤ (v9 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqR h10)) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (cat (atVar z) (atVar v4) (right (left rfl))) (atVar c) (right (left (left rfl)))) (cat (cat (cat (atVar v9) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (left (right (left rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar v4) (atVar v9) (left (right rfl))) (left (right (right rfl)))) (cat (atVar c) (atVar z) (left (right rfl))) (right (left (left (left (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p30 : v20 ≤ u :=
          (show v20 ≤ u from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h21)) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (cat (atVar z) (atVar v4) (right (left rfl))) (cat (atVar v15) (atVar v20) (left (right rfl))) (right (right (left (left rfl))))) (cat (cat (atVar u) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar u) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v20) (atVar z) (left (right rfl))) (left (left (right (left (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p31 : u ≤ v20 :=
          (show u ≤ v20 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h16)) (Nat.add_le_add (eqR h21) bad0)) 0 (cat (cat (atVar z) (atVar v15) (right (left rfl))) (cat (cat (atVar u) (atVar v4) (left (right rfl))) (cat (atVar v20) (atConst 1) (left rfl)) (left (right (left rfl)))) (right (left (right (right (left rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar z) (atVar v4) (right (left rfl))) (right (right rfl))) (cat (cat (atVar v15) (atVar v20) (left (right rfl))) (atVar u) (right (left (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        rw [e12,e23]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inl p13), ⟨(Or.inl p13), (Or.inl hs1)⟩⟩⟩,
            (extBag rfl rfl rfl rfl rfl rfl rfl (Nat.le_antisymm p24 p25) (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) rfl (Nat.le_antisymm p30 p31) rfl rfl rfl)⟩
      · intro hs3
        have p4 : c ≤ C :=
          (show c ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (atVar c) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar c) (atVar C) (right (left rfl))) (atConst 2) (left (left rfl))))))
        let v5 := (min C c)
        have h6 : (v5 = c) := minR p4
        have p7 : v5 ≤ C :=
          (show v5 ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h6))) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (cat (atVar c) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar C) (atVar c) (left (right rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        let v8 := (C - v5)
        have h9 : ((v5 + v8) = C) := rejoin p7
        let v10 := (c - v5)
        have h11 : ((v5 + v10) = c) := rejoin (eqL h6)
        let y12 : Bag := ⟨o,a,w,x,A,b,B,v8,(z + v5),v10,e,(u + v5),d,f,g⟩
        have e13 : r2 l = y12 := by
          unfold r2
          exact rfl
        have p14 : (0 + 1) ≤ v8 :=
          (show (0 + 1) ≤ v8 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h9)) (Nat.add_le_add hs3 (eqL h6))) 0 (cat (cat (cat (atVar v8) (atConst 1) (left rfl)) (atVar C) (right (left rfl))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (atConst 0) (atConst 1) rfl) (cat (atVar v5) (atVar v8) (left (right rfl))) (right (right rfl))) (cat (atVar C) (atVar c) (left (right rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p15 : v10 ≤ 0 :=
          (show v10 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h6) (Nat.add_le_add (eqL h11) bad0)) 0 (cat (atVar c) (cat (cat (atVar v5) (atVar v10) (right (left rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar c) (atVar v10) (left (right rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p16 : (z + v5) ≤ (u + v5) :=
          (show (z + v5) ≤ (u + v5) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (atVar z) (cat (cat (cat (atVar u) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (right (left rfl)))) (cat (cat (atConst 0) (cat (cat (atVar z) (atVar v5) (right (left rfl))) (atVar u) (right (left (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v17 := (min (u + v5) (z + v5))
        have h18 : (v17 = (z + v5)) := minR p16
        let v19 := ((z + v5) - v17)
        have h20 : ((v17 + v19) = (z + v5)) := rejoin (eqL h18)
        have p21 : v17 ≤ (u + v5) :=
          (show v17 ≤ (u + v5) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h18)) (Nat.add_le_add bad0 (Nat.zero_le u))) 0 (cat (cat (atVar z) (atVar v17) (right (left rfl))) (cat (cat (cat (atVar u) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atConst 0) (cat (atVar z) (atVar v5) (right (left rfl))) (right (right rfl))) (cat (atVar v17) (atVar u) (right (left rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v22 := ((u + v5) - v17)
        have h23 : ((v17 + v22) = (u + v5)) := rejoin p21
        let y24 : Bag := ⟨o,a,w,x,A,b,B,(v8 + v17),v19,(v10 + v17),e,v22,d,f,g⟩
        have e25 : m2 y12 = y24 := by
          unfold m2
          exact rfl
        have p26 : (v8 + v17) ≤ C :=
          (show (v8 + v17) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h9)) (Nat.add_le_add (eqL h18) bad0)) 0 (cat (cat (atVar z) (cat (atVar v5) (atVar v8) (left (right rfl))) (right (right (left rfl)))) (cat (atVar v17) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left rfl)))))) (cat (cat (cat (atConst 0) (atVar C) (right rfl)) (cat (cat (atVar z) (atVar v5) (right (left rfl))) (cat (atVar v8) (atVar v17) (right (left rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p27 : C ≤ (v8 + v17) :=
          (show C ≤ (v8 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqR h9)) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (cat (atVar z) (atVar v5) (right (left rfl))) (atVar C) (right (left (left rfl)))) (cat (cat (cat (atVar v8) (atVar v17) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (left (right (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar v5) (atVar v8) (left (right rfl))) (left (right (right rfl)))) (cat (atVar C) (atVar z) (left (right rfl))) (right (left (left (left (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p28 : v19 ≤ z :=
          (show v19 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h20)) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (cat (atVar z) (atVar v5) (right (left rfl))) (cat (atVar v17) (atVar v19) (left (right rfl))) (right (right (left (left rfl))))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (left (both rfl))))) (cat (cat (cat (atVar v17) (cat (atVar z) (atVar v5) (right (left rfl))) (left (right (right rfl)))) (cat (atVar v19) (atVar z) (left (right rfl))) (left (right (left (both rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p29 : z ≤ v19 :=
          (show z ≤ v19 from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 (Nat.zero_le v19))) 0 (cat (atVar z) (cat (cat (atVar v19) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left rfl))) (cat (cat (atConst 0) (cat (atVar z) (atVar v19) (right (left rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        have p30 : (v10 + v17) ≤ c :=
          (show (v10 + v17) ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h18)) (Nat.add_le_add (eqL h11) bad0)) 0 (cat (cat (atVar z) (atVar v17) (right (left rfl))) (cat (cat (atVar v5) (atVar v10) (right (left rfl))) (cat (atVar c) (atConst 1) (left rfl)) (right (left (left rfl)))) (right (right (left (right (left rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar z) (atVar v5) (right (left rfl))) (right (right rfl))) (cat (atVar c) (cat (atVar v10) (atVar v17) (left (right rfl))) (left (right (right rfl)))) (right (right (right (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p31 : c ≤ (v10 + v17) :=
          (show c ≤ (v10 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) bad0) (Nat.add_le_add (eqR h11) (Nat.zero_le z))) 0 (cat (cat (cat (atVar z) (atVar v5) (right (left rfl))) (cat (cat (atVar v10) (atVar v17) (left (right rfl))) (atConst 1) (left (left rfl))) (right (right (left (left rfl))))) (cat (atVar c) (atConst 0) (left rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar v17) (atVar c) (right (left rfl))) (cat (cat (atVar v5) (atVar v10) (right (left rfl))) (atVar z) (left (left (right rfl)))) (left (right (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p32 : v22 ≤ u :=
          (show v22 ≤ u from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h23)) (Nat.add_le_add bad0 (Nat.zero_le z))) 0 (cat (cat (cat (atVar z) (atVar v5) (right (left rfl))) (cat (atVar v17) (atVar v22) (left (right rfl))) (right (right (left (left rfl))))) (cat (cat (atVar u) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar u) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v22) (atVar z) (left (right rfl))) (left (left (right (left (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p33 : u ≤ v22 :=
          (show u ≤ v22 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 (eqL h18)) (Nat.add_le_add (eqR h23) bad0)) 0 (cat (cat (atVar z) (atVar v17) (right (left rfl))) (cat (cat (atVar u) (atVar v5) (left (right rfl))) (cat (atVar v22) (atConst 1) (left rfl)) (left (right (left rfl)))) (right (left (right (right (left rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar z) (atVar v5) (right (left rfl))) (right (right rfl))) (cat (cat (atVar v17) (atVar v22) (left (right rfl))) (atVar u) (right (left (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        rw [e13,e25]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inr hs1), ⟨(Or.inr p15), (Or.inl hs1)⟩⟩⟩,
            (extBag rfl rfl rfl rfl rfl rfl rfl (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) (Nat.le_antisymm p30 p31) rfl (Nat.le_antisymm p32 p33) rfl rfl rfl)⟩

#print axioms revMove2

end WidthFive
