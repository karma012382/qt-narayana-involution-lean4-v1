import WidthFive.Domains

namespace WidthFive
open Cert
set_option linter.unusedVariables false
set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

theorem revMove3 (l : Bag) (hyp : Tiny3 l) :
    Tiny2 (r3 l) ∧ m3 (r3 l) = l := by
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
    refine Or.elim hyp.2.2 ?_ ?_
    · intro hs2
      refine altLe C b ?_ ?_
      · intro hs3
        let v4 := (min C b)
        have h5 : (v4 = C) := Nat.min_eq_left hs3
        have p6 : v4 ≤ b :=
          (show v4 ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h5))) 0 (cat (cat (atVar b) (atConst 1) (left rfl)) (cat (atVar C) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar v4) (cat (atVar b) (atVar C) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v7 := (b - v4)
        have h8 : ((v4 + v7) = b) := rejoin p6
        let v9 := (C - v4)
        have h10 : ((v4 + v9) = C) := rejoin (eqL h5)
        let y11 : Bag := ⟨o,a,w,x,A,v7,(B + v4),v9,z,(c + v4),e,u,d,f,g⟩
        have e12 : r3 l = y11 := by
          unfold r3
          exact rfl
        have p13 : v9 ≤ 0 :=
          (show v9 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h5) (Nat.add_le_add (eqL h10) bad0)) 0 (cat (atVar C) (cat (cat (atVar v4) (atVar v9) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v4) (cat (atVar C) (atVar v9) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p14 : (B + v4) ≤ (c + v4) :=
          (show (B + v4) ≤ (c + v4) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (atVar B) (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar B) (atVar v4) (left (right rfl))) (atVar c) (left (right (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v15 := (min (B + v4) (c + v4))
        have h16 : (v15 = (B + v4)) := Nat.min_eq_left p14
        let v17 := ((B + v4) - v15)
        have h18 : ((v15 + v17) = (B + v4)) := rejoin (eqL h16)
        have p19 : v15 ≤ (c + v4) :=
          (show v15 ≤ (c + v4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h16)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (atVar B) (atVar v15) (left (right rfl))) (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (atVar v15) (atVar c) (right (left rfl))) (left (right (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v20 := ((c + v4) - v15)
        have h21 : ((v15 + v20) = (c + v4)) := rejoin p19
        let y22 : Bag := ⟨o,a,w,x,A,(v7 + v15),v17,(v9 + v15),z,v20,e,u,d,f,g⟩
        have e23 : m3 y11 = y22 := by
          unfold m3
          exact rfl
        have p24 : (v7 + v15) ≤ b :=
          (show (v7 + v15) ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h8) hs1) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v7) (left (right rfl))) (atVar B) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar b) (atConst 1) (left rfl)) (right (left rfl))) (left (right (right (left (left rfl)))))) (cat (cat (cat (atVar b) (atConst 0) (left rfl)) (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v7) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (right (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p25 : b ≤ (v7 + v15) :=
          (show b ≤ (v7 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqR h8)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (atVar b) (left (right (left rfl)))) (cat (cat (cat (atVar v7) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (left (right rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar v4) (atVar v7) (left (right rfl))) (left (right (right rfl)))) (cat (atVar b) (atVar B) (right (left rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p26 : v17 ≤ B :=
          (show v17 ≤ B from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h18)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v17) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar B) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v15) (cat (atVar B) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v17) (atVar B) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p27 : B ≤ v17 :=
          (show B ≤ v17 from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le v17))) 0 (cat (atVar B) (cat (cat (atVar v17) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar v17) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        have p28 : (v9 + v15) ≤ C :=
          (show (v9 + v15) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h10) hs1) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v9) (left (right rfl))) (atVar B) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (left (right (right (left (left rfl)))))) (cat (cat (cat (atVar C) (atConst 0) (left rfl)) (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v9) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (right (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p29 : C ≤ (v9 + v15) :=
          (show C ≤ (v9 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h16)) (Nat.add_le_add (Nat.zero_le B) (eqR h10))) 0 (cat (cat (cat (cat (atVar v9) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar B) (atVar v4) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar C) (right rfl)) (left (right (left (left (left rfl)))))) (cat (cat (cat (atVar C) (atVar v15) (left (right rfl))) (cat (atVar B) (cat (atVar v4) (atVar v9) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p30 : v20 ≤ c :=
          (show v20 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h21)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v20) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right (left (left (left rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar c) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v20) (atVar B) (right (left rfl))) (right (left (left (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p31 : c ≤ v20 :=
          (show c ≤ v20 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h16)) (Nat.add_le_add (eqR h21) bad0)) 0 (cat (cat (atVar B) (atVar v15) (left (right rfl))) (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v20) (atConst 1) (left rfl)) (left (right (left rfl)))) (left (right (left (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v15) (atVar v20) (left (right rfl))) (atVar c) (right (left (left rfl)))) (left (right (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        rw [e12,e23]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inl p13), (Or.inl hs2)⟩⟩,
            (extBag rfl rfl rfl rfl rfl (Nat.le_antisymm p24 p25) (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) rfl (Nat.le_antisymm p30 p31) rfl rfl rfl rfl rfl)⟩
      · intro hs3
        have p4 : b ≤ C :=
          (show b ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (atVar b) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar b) (atVar C) (right (left rfl))) (atConst 2) (left (left rfl))))))
        let v5 := (min C b)
        have h6 : (v5 = b) := minR p4
        let v7 := (b - v5)
        have h8 : ((v5 + v7) = b) := rejoin (eqL h6)
        have p9 : v5 ≤ C :=
          (show v5 ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h6))) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (cat (atVar b) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar C) (atVar b) (left (right rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        let v10 := (C - v5)
        have h11 : ((v5 + v10) = C) := rejoin p9
        let y12 : Bag := ⟨o,a,w,x,A,v7,(B + v5),v10,z,(c + v5),e,u,d,f,g⟩
        have e13 : r3 l = y12 := by
          unfold r3
          exact rfl
        have p14 : (0 + 1) ≤ v10 :=
          (show (0 + 1) ≤ v10 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h11)) (Nat.add_le_add hs3 (eqL h6))) 0 (cat (cat (cat (atVar v10) (atConst 1) (left rfl)) (atVar C) (right (left rfl))) (cat (cat (atVar b) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atConst 0) (atConst 1) rfl) (cat (atVar v5) (atVar v10) (right (left rfl))) (right (right rfl))) (cat (atVar C) (atVar b) (left (right rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p15 : v7 ≤ 0 :=
          (show v7 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h6) (Nat.add_le_add (eqL h8) bad0)) 0 (cat (atVar b) (cat (cat (atVar v5) (atVar v7) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar b) (atVar v7) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p16 : (B + v5) ≤ (c + v5) :=
          (show (B + v5) ≤ (c + v5) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (atVar B) (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar B) (atVar v5) (left (right rfl))) (atVar c) (left (right (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v17 := (min (B + v5) (c + v5))
        have h18 : (v17 = (B + v5)) := Nat.min_eq_left p16
        let v19 := ((B + v5) - v17)
        have h20 : ((v17 + v19) = (B + v5)) := rejoin (eqL h18)
        have p21 : v17 ≤ (c + v5) :=
          (show v17 ≤ (c + v5) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (atVar B) (atVar v17) (left (right rfl))) (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar v17) (atVar c) (right (left rfl))) (left (right (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v22 := ((c + v5) - v17)
        have h23 : ((v17 + v22) = (c + v5)) := rejoin p21
        let y24 : Bag := ⟨o,a,w,x,A,(v7 + v17),v19,(v10 + v17),z,v22,e,u,d,f,g⟩
        have e25 : m3 y12 = y24 := by
          unfold m3
          exact rfl
        have p26 : (v7 + v17) ≤ b :=
          (show (v7 + v17) ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h8) hs1) (Nat.add_le_add (eqL h18) bad0)) 0 (cat (cat (cat (atVar v5) (atVar v7) (left (right rfl))) (atVar B) (right (left (left rfl)))) (cat (atVar v17) (cat (atVar b) (atConst 1) (left rfl)) (right (left rfl))) (left (right (right (left (left rfl)))))) (cat (cat (cat (atVar b) (atConst 0) (left rfl)) (cat (cat (atVar B) (atVar v5) (left (right rfl))) (cat (atVar v7) (atVar v17) (right (left rfl))) (left (right (left (right rfl))))) (right (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p27 : b ≤ (v7 + v17) :=
          (show b ≤ (v7 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h18)) (Nat.add_le_add (Nat.zero_le B) (eqR h8))) 0 (cat (cat (cat (cat (atVar v7) (atVar v17) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar B) (atVar v5) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar b) (right rfl)) (left (right (left (left (left rfl)))))) (cat (cat (cat (atVar b) (atVar v17) (left (right rfl))) (cat (atVar B) (cat (atVar v5) (atVar v7) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p28 : v19 ≤ B :=
          (show v19 ≤ B from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h20)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v19) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar B) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v17) (cat (atVar B) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v19) (atVar B) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p29 : B ≤ v19 :=
          (show B ≤ v19 from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le v19))) 0 (cat (atVar B) (cat (cat (atVar v19) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar v19) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        have p30 : (v10 + v17) ≤ C :=
          (show (v10 + v17) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add (eqL h11) bad0)) 0 (cat (cat (atVar B) (atVar v17) (left (right rfl))) (cat (cat (atVar v5) (atVar v10) (right (left rfl))) (cat (atVar C) (atConst 1) (left rfl)) (right (left (left rfl)))) (left (right (right (left (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar C) (cat (atVar v10) (atVar v17) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p31 : C ≤ (v10 + v17) :=
          (show C ≤ (v10 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqR h11)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (atVar C) (left (right (left rfl)))) (cat (cat (cat (atVar v10) (atVar v17) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (right (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar v5) (atVar v10) (right (left rfl))) (right (left (right rfl)))) (cat (atVar C) (atVar B) (right (left rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p32 : v22 ≤ c :=
          (show v22 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h23)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v22) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right (left (left (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar c) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v22) (atVar B) (right (left rfl))) (right (left (left (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p33 : c ≤ v22 :=
          (show c ≤ v22 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add (eqR h23) bad0)) 0 (cat (cat (atVar B) (atVar v17) (left (right rfl))) (cat (cat (atVar c) (atVar v5) (left (right rfl))) (cat (atVar v22) (atConst 1) (left rfl)) (left (right (left rfl)))) (left (right (left (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v17) (atVar v22) (left (right rfl))) (atVar c) (right (left (left rfl)))) (left (right (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        rw [e13,e25]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inr p15), (Or.inl hs2)⟩⟩,
            (extBag rfl rfl rfl rfl rfl (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) (Nat.le_antisymm p30 p31) rfl (Nat.le_antisymm p32 p33) rfl rfl rfl rfl rfl)⟩
    · intro hs2
      refine altLe C b ?_ ?_
      · intro hs3
        let v4 := (min C b)
        have h5 : (v4 = C) := Nat.min_eq_left hs3
        have p6 : v4 ≤ b :=
          (show v4 ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h5))) 0 (cat (cat (atVar b) (atConst 1) (left rfl)) (cat (atVar C) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar v4) (cat (atVar b) (atVar C) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v7 := (b - v4)
        have h8 : ((v4 + v7) = b) := rejoin p6
        let v9 := (C - v4)
        have h10 : ((v4 + v9) = C) := rejoin (eqL h5)
        let y11 : Bag := ⟨o,a,w,x,A,v7,(B + v4),v9,z,(c + v4),e,u,d,f,g⟩
        have e12 : r3 l = y11 := by
          unfold r3
          exact rfl
        have p13 : v9 ≤ 0 :=
          (show v9 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h5) (Nat.add_le_add (eqL h10) bad0)) 0 (cat (atVar C) (cat (cat (atVar v4) (atVar v9) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v4) (cat (atVar C) (atVar v9) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p14 : (B + v4) ≤ (c + v4) :=
          (show (B + v4) ≤ (c + v4) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (atVar B) (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar B) (atVar v4) (left (right rfl))) (atVar c) (left (right (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v15 := (min (B + v4) (c + v4))
        have h16 : (v15 = (B + v4)) := Nat.min_eq_left p14
        let v17 := ((B + v4) - v15)
        have h18 : ((v15 + v17) = (B + v4)) := rejoin (eqL h16)
        have p19 : v15 ≤ (c + v4) :=
          (show v15 ≤ (c + v4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h16)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (atVar B) (atVar v15) (left (right rfl))) (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (atVar v15) (atVar c) (right (left rfl))) (left (right (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v20 := ((c + v4) - v15)
        have h21 : ((v15 + v20) = (c + v4)) := rejoin p19
        let y22 : Bag := ⟨o,a,w,x,A,(v7 + v15),v17,(v9 + v15),z,v20,e,u,d,f,g⟩
        have e23 : m3 y11 = y22 := by
          unfold m3
          exact rfl
        have p24 : (v7 + v15) ≤ b :=
          (show (v7 + v15) ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h8) hs1) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v7) (left (right rfl))) (atVar B) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar b) (atConst 1) (left rfl)) (right (left rfl))) (left (right (right (left (left rfl)))))) (cat (cat (cat (atVar b) (atConst 0) (left rfl)) (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v7) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (right (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p25 : b ≤ (v7 + v15) :=
          (show b ≤ (v7 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqR h8)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (atVar b) (left (right (left rfl)))) (cat (cat (cat (atVar v7) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (left (right rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar v4) (atVar v7) (left (right rfl))) (left (right (right rfl)))) (cat (atVar b) (atVar B) (right (left rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p26 : v17 ≤ B :=
          (show v17 ≤ B from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h18)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v17) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar B) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v15) (cat (atVar B) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v17) (atVar B) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p27 : B ≤ v17 :=
          (show B ≤ v17 from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le v17))) 0 (cat (atVar B) (cat (cat (atVar v17) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar v17) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        have p28 : (v9 + v15) ≤ C :=
          (show (v9 + v15) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h10) hs1) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v9) (left (right rfl))) (atVar B) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (left (right (right (left (left rfl)))))) (cat (cat (cat (atVar C) (atConst 0) (left rfl)) (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v9) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (right (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p29 : C ≤ (v9 + v15) :=
          (show C ≤ (v9 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h16)) (Nat.add_le_add (Nat.zero_le B) (eqR h10))) 0 (cat (cat (cat (cat (atVar v9) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar B) (atVar v4) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar C) (right rfl)) (left (right (left (left (left rfl)))))) (cat (cat (cat (atVar C) (atVar v15) (left (right rfl))) (cat (atVar B) (cat (atVar v4) (atVar v9) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p30 : v20 ≤ c :=
          (show v20 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h21)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v20) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right (left (left (left rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar c) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v20) (atVar B) (right (left rfl))) (right (left (left (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p31 : c ≤ v20 :=
          (show c ≤ v20 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h16)) (Nat.add_le_add (eqR h21) bad0)) 0 (cat (cat (atVar B) (atVar v15) (left (right rfl))) (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v20) (atConst 1) (left rfl)) (left (right (left rfl)))) (left (right (left (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v15) (atVar v20) (left (right rfl))) (atVar c) (right (left (left rfl)))) (left (right (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        rw [e12,e23]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inl p13), (Or.inr hs2)⟩⟩,
            (extBag rfl rfl rfl rfl rfl (Nat.le_antisymm p24 p25) (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) rfl (Nat.le_antisymm p30 p31) rfl rfl rfl rfl rfl)⟩
      · intro hs3
        have p4 : b ≤ C :=
          (show b ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (atVar b) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar b) (atVar C) (right (left rfl))) (atConst 2) (left (left rfl))))))
        let v5 := (min C b)
        have h6 : (v5 = b) := minR p4
        let v7 := (b - v5)
        have h8 : ((v5 + v7) = b) := rejoin (eqL h6)
        have p9 : v5 ≤ C :=
          (show v5 ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h6))) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (cat (atVar b) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar C) (atVar b) (left (right rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        let v10 := (C - v5)
        have h11 : ((v5 + v10) = C) := rejoin p9
        let y12 : Bag := ⟨o,a,w,x,A,v7,(B + v5),v10,z,(c + v5),e,u,d,f,g⟩
        have e13 : r3 l = y12 := by
          unfold r3
          exact rfl
        have p14 : (0 + 1) ≤ v10 :=
          (show (0 + 1) ≤ v10 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h11)) (Nat.add_le_add hs3 (eqL h6))) 0 (cat (cat (cat (atVar v10) (atConst 1) (left rfl)) (atVar C) (right (left rfl))) (cat (cat (atVar b) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atConst 0) (atConst 1) rfl) (cat (atVar v5) (atVar v10) (right (left rfl))) (right (right rfl))) (cat (atVar C) (atVar b) (left (right rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p15 : v7 ≤ 0 :=
          (show v7 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h6) (Nat.add_le_add (eqL h8) bad0)) 0 (cat (atVar b) (cat (cat (atVar v5) (atVar v7) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar b) (atVar v7) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p16 : (B + v5) ≤ (c + v5) :=
          (show (B + v5) ≤ (c + v5) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (atVar B) (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar B) (atVar v5) (left (right rfl))) (atVar c) (left (right (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v17 := (min (B + v5) (c + v5))
        have h18 : (v17 = (B + v5)) := Nat.min_eq_left p16
        let v19 := ((B + v5) - v17)
        have h20 : ((v17 + v19) = (B + v5)) := rejoin (eqL h18)
        have p21 : v17 ≤ (c + v5) :=
          (show v17 ≤ (c + v5) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (atVar B) (atVar v17) (left (right rfl))) (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar v17) (atVar c) (right (left rfl))) (left (right (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v22 := ((c + v5) - v17)
        have h23 : ((v17 + v22) = (c + v5)) := rejoin p21
        let y24 : Bag := ⟨o,a,w,x,A,(v7 + v17),v19,(v10 + v17),z,v22,e,u,d,f,g⟩
        have e25 : m3 y12 = y24 := by
          unfold m3
          exact rfl
        have p26 : (v7 + v17) ≤ b :=
          (show (v7 + v17) ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h8) hs1) (Nat.add_le_add (eqL h18) bad0)) 0 (cat (cat (cat (atVar v5) (atVar v7) (left (right rfl))) (atVar B) (right (left (left rfl)))) (cat (atVar v17) (cat (atVar b) (atConst 1) (left rfl)) (right (left rfl))) (left (right (right (left (left rfl)))))) (cat (cat (cat (atVar b) (atConst 0) (left rfl)) (cat (cat (atVar B) (atVar v5) (left (right rfl))) (cat (atVar v7) (atVar v17) (right (left rfl))) (left (right (left (right rfl))))) (right (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p27 : b ≤ (v7 + v17) :=
          (show b ≤ (v7 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h18)) (Nat.add_le_add (Nat.zero_le B) (eqR h8))) 0 (cat (cat (cat (cat (atVar v7) (atVar v17) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar B) (atVar v5) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar b) (right rfl)) (left (right (left (left (left rfl)))))) (cat (cat (cat (atVar b) (atVar v17) (left (right rfl))) (cat (atVar B) (cat (atVar v5) (atVar v7) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p28 : v19 ≤ B :=
          (show v19 ≤ B from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h20)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v19) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar B) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v17) (cat (atVar B) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v19) (atVar B) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p29 : B ≤ v19 :=
          (show B ≤ v19 from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le v19))) 0 (cat (atVar B) (cat (cat (atVar v19) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar B) (atVar v19) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        have p30 : (v10 + v17) ≤ C :=
          (show (v10 + v17) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add (eqL h11) bad0)) 0 (cat (cat (atVar B) (atVar v17) (left (right rfl))) (cat (cat (atVar v5) (atVar v10) (right (left rfl))) (cat (atVar C) (atConst 1) (left rfl)) (right (left (left rfl)))) (left (right (right (left (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar C) (cat (atVar v10) (atVar v17) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p31 : C ≤ (v10 + v17) :=
          (show C ≤ (v10 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqR h11)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (atVar C) (left (right (left rfl)))) (cat (cat (cat (atVar v10) (atVar v17) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (right (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar v5) (atVar v10) (right (left rfl))) (right (left (right rfl)))) (cat (atVar C) (atVar B) (right (left rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p32 : v22 ≤ c :=
          (show v22 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h23)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v22) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right (left (left (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar c) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v22) (atVar B) (right (left rfl))) (right (left (left (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p33 : c ≤ v22 :=
          (show c ≤ v22 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add (eqR h23) bad0)) 0 (cat (cat (atVar B) (atVar v17) (left (right rfl))) (cat (cat (atVar c) (atVar v5) (left (right rfl))) (cat (atVar v22) (atConst 1) (left rfl)) (left (right (left rfl)))) (left (right (left (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar B) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v17) (atVar v22) (left (right rfl))) (atVar c) (right (left (left rfl)))) (left (right (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        rw [e13,e25]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inr p15), (Or.inr hs2)⟩⟩,
            (extBag rfl rfl rfl rfl rfl (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) (Nat.le_antisymm p30 p31) rfl (Nat.le_antisymm p32 p33) rfl rfl rfl rfl rfl)⟩
  · intro hs1
    refine Or.elim hyp.2.2 ?_ ?_
    · intro hs2
      refine altLe C b ?_ ?_
      · intro hs3
        let v4 := (min C b)
        have h5 : (v4 = C) := Nat.min_eq_left hs3
        have p6 : v4 ≤ b :=
          (show v4 ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h5))) 0 (cat (cat (atVar b) (atConst 1) (left rfl)) (cat (atVar C) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar v4) (cat (atVar b) (atVar C) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v7 := (b - v4)
        have h8 : ((v4 + v7) = b) := rejoin p6
        let v9 := (C - v4)
        have h10 : ((v4 + v9) = C) := rejoin (eqL h5)
        let y11 : Bag := ⟨o,a,w,x,A,v7,(B + v4),v9,z,(c + v4),e,u,d,f,g⟩
        have e12 : r3 l = y11 := by
          unfold r3
          exact rfl
        have p13 : v9 ≤ 0 :=
          (show v9 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h5) (Nat.add_le_add (eqL h10) bad0)) 0 (cat (atVar C) (cat (cat (atVar v4) (atVar v9) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v4) (cat (atVar C) (atVar v9) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p14 : (c + v4) ≤ (B + v4) :=
          (show (c + v4) ≤ (B + v4) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (atVar c) (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar c) (atVar v4) (left (right rfl))) (atVar B) (right (left (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v15 := (min (B + v4) (c + v4))
        have h16 : (v15 = (c + v4)) := minR p14
        have p17 : v15 ≤ (B + v4) :=
          (show v15 ≤ (B + v4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h16)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (atVar c) (atVar v15) (left (right rfl))) (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (atVar v15) (atVar B) (right (left rfl))) (right (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v18 := ((B + v4) - v15)
        have h19 : ((v15 + v18) = (B + v4)) := rejoin p17
        let v20 := ((c + v4) - v15)
        have h21 : ((v15 + v20) = (c + v4)) := rejoin (eqL h16)
        let y22 : Bag := ⟨o,a,w,x,A,(v7 + v15),v18,(v9 + v15),z,v20,e,u,d,f,g⟩
        have e23 : m3 y11 = y22 := by
          unfold m3
          exact rfl
        have p24 : (v7 + v15) ≤ b :=
          (show (v7 + v15) ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h8) hs1) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v7) (left (right rfl))) (atVar c) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar b) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar b) (atConst 0) (left rfl)) (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v7) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p25 : b ≤ (v7 + v15) :=
          (show b ≤ (v7 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqR h8)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (atVar b) (right (left (left rfl)))) (cat (cat (cat (atVar v7) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (left (right rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar v4) (atVar v7) (left (right rfl))) (left (right (right rfl)))) (cat (atVar b) (atVar c) (left (right rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p26 : v18 ≤ B :=
          (show v18 ≤ B from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h19)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v18) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar B) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar B) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v18) (atVar c) (right (left rfl))) (left (right (left (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p27 : B ≤ v18 :=
          (show B ≤ v18 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h16)) (Nat.add_le_add (eqR h19) bad0)) 0 (cat (cat (atVar c) (atVar v15) (left (right rfl))) (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v18) (atConst 1) (left rfl)) (left (right (left rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v15) (atVar v18) (left (right rfl))) (atVar B) (right (left (left rfl)))) (right (left (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p28 : (v9 + v15) ≤ C :=
          (show (v9 + v15) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h10) hs1) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v9) (left (right rfl))) (atVar c) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar C) (atConst 0) (left rfl)) (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v9) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p29 : C ≤ (v9 + v15) :=
          (show C ≤ (v9 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h16)) (Nat.add_le_add (Nat.zero_le c) (eqR h10))) 0 (cat (cat (cat (cat (atVar v9) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar c) (atVar v4) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar C) (right rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar C) (atVar v15) (left (right rfl))) (cat (atVar c) (cat (atVar v4) (atVar v9) (left (right rfl))) (left (right (right rfl)))) (left (right (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p30 : v20 ≤ c :=
          (show v20 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h21)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v20) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v15) (cat (atVar c) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v20) (atVar c) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p31 : c ≤ v20 :=
          (show c ≤ v20 from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le v20))) 0 (cat (atVar c) (cat (cat (atVar v20) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar c) (atVar v20) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        rw [e12,e23]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inl p13), (Or.inl hs2)⟩⟩,
            (extBag rfl rfl rfl rfl rfl (Nat.le_antisymm p24 p25) (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) rfl (Nat.le_antisymm p30 p31) rfl rfl rfl rfl rfl)⟩
      · intro hs3
        have p4 : b ≤ C :=
          (show b ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (atVar b) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar b) (atVar C) (right (left rfl))) (atConst 2) (left (left rfl))))))
        let v5 := (min C b)
        have h6 : (v5 = b) := minR p4
        let v7 := (b - v5)
        have h8 : ((v5 + v7) = b) := rejoin (eqL h6)
        have p9 : v5 ≤ C :=
          (show v5 ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h6))) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (cat (atVar b) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar C) (atVar b) (left (right rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        let v10 := (C - v5)
        have h11 : ((v5 + v10) = C) := rejoin p9
        let y12 : Bag := ⟨o,a,w,x,A,v7,(B + v5),v10,z,(c + v5),e,u,d,f,g⟩
        have e13 : r3 l = y12 := by
          unfold r3
          exact rfl
        have p14 : (0 + 1) ≤ v10 :=
          (show (0 + 1) ≤ v10 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h11)) (Nat.add_le_add hs3 (eqL h6))) 0 (cat (cat (cat (atVar v10) (atConst 1) (left rfl)) (atVar C) (right (left rfl))) (cat (cat (atVar b) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atConst 0) (atConst 1) rfl) (cat (atVar v5) (atVar v10) (right (left rfl))) (right (right rfl))) (cat (atVar C) (atVar b) (left (right rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p15 : v7 ≤ 0 :=
          (show v7 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h6) (Nat.add_le_add (eqL h8) bad0)) 0 (cat (atVar b) (cat (cat (atVar v5) (atVar v7) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar b) (atVar v7) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p16 : (c + v5) ≤ (B + v5) :=
          (show (c + v5) ≤ (B + v5) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (atVar c) (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar c) (atVar v5) (left (right rfl))) (atVar B) (right (left (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v17 := (min (B + v5) (c + v5))
        have h18 : (v17 = (c + v5)) := minR p16
        have p19 : v17 ≤ (B + v5) :=
          (show v17 ≤ (B + v5) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (atVar c) (atVar v17) (left (right rfl))) (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar v17) (atVar B) (right (left rfl))) (right (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v20 := ((B + v5) - v17)
        have h21 : ((v17 + v20) = (B + v5)) := rejoin p19
        let v22 := ((c + v5) - v17)
        have h23 : ((v17 + v22) = (c + v5)) := rejoin (eqL h18)
        let y24 : Bag := ⟨o,a,w,x,A,(v7 + v17),v20,(v10 + v17),z,v22,e,u,d,f,g⟩
        have e25 : m3 y12 = y24 := by
          unfold m3
          exact rfl
        have p26 : (v7 + v17) ≤ b :=
          (show (v7 + v17) ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h8) hs1) (Nat.add_le_add (eqL h18) bad0)) 0 (cat (cat (cat (atVar v5) (atVar v7) (left (right rfl))) (atVar c) (right (left (left rfl)))) (cat (atVar v17) (cat (atVar b) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar b) (atConst 0) (left rfl)) (cat (cat (atVar c) (atVar v5) (left (right rfl))) (cat (atVar v7) (atVar v17) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p27 : b ≤ (v7 + v17) :=
          (show b ≤ (v7 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h18)) (Nat.add_le_add (Nat.zero_le c) (eqR h8))) 0 (cat (cat (cat (cat (atVar v7) (atVar v17) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar c) (atVar v5) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar b) (right rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar b) (atVar v17) (left (right rfl))) (cat (atVar c) (cat (atVar v5) (atVar v7) (left (right rfl))) (left (right (right rfl)))) (left (right (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p28 : v20 ≤ B :=
          (show v20 ≤ B from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h21)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v20) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar B) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar B) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v20) (atVar c) (right (left rfl))) (left (right (left (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p29 : B ≤ v20 :=
          (show B ≤ v20 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add (eqR h21) bad0)) 0 (cat (cat (atVar c) (atVar v17) (left (right rfl))) (cat (cat (atVar B) (atVar v5) (left (right rfl))) (cat (atVar v20) (atConst 1) (left rfl)) (left (right (left rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v17) (atVar v20) (left (right rfl))) (atVar B) (right (left (left rfl)))) (right (left (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p30 : (v10 + v17) ≤ C :=
          (show (v10 + v17) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add (eqL h11) bad0)) 0 (cat (cat (atVar c) (atVar v17) (left (right rfl))) (cat (cat (atVar v5) (atVar v10) (right (left rfl))) (cat (atVar C) (atConst 1) (left rfl)) (right (left (left rfl)))) (right (left (right (left (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar C) (cat (atVar v10) (atVar v17) (left (right rfl))) (left (right (right rfl)))) (right (left (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p31 : C ≤ (v10 + v17) :=
          (show C ≤ (v10 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqR h11)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (atVar C) (right (left (left rfl)))) (cat (cat (cat (atVar v10) (atVar v17) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (right (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar v5) (atVar v10) (right (left rfl))) (right (left (right rfl)))) (cat (atVar C) (atVar c) (left (right rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p32 : v22 ≤ c :=
          (show v22 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h23)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v22) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v17) (cat (atVar c) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v22) (atVar c) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p33 : c ≤ v22 :=
          (show c ≤ v22 from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le v22))) 0 (cat (atVar c) (cat (cat (atVar v22) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar c) (atVar v22) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        rw [e13,e25]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inr p15), (Or.inl hs2)⟩⟩,
            (extBag rfl rfl rfl rfl rfl (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) (Nat.le_antisymm p30 p31) rfl (Nat.le_antisymm p32 p33) rfl rfl rfl rfl rfl)⟩
    · intro hs2
      refine altLe C b ?_ ?_
      · intro hs3
        let v4 := (min C b)
        have h5 : (v4 = C) := Nat.min_eq_left hs3
        have p6 : v4 ≤ b :=
          (show v4 ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h5))) 0 (cat (cat (atVar b) (atConst 1) (left rfl)) (cat (atVar C) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar v4) (cat (atVar b) (atVar C) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v7 := (b - v4)
        have h8 : ((v4 + v7) = b) := rejoin p6
        let v9 := (C - v4)
        have h10 : ((v4 + v9) = C) := rejoin (eqL h5)
        let y11 : Bag := ⟨o,a,w,x,A,v7,(B + v4),v9,z,(c + v4),e,u,d,f,g⟩
        have e12 : r3 l = y11 := by
          unfold r3
          exact rfl
        have p13 : v9 ≤ 0 :=
          (show v9 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h5) (Nat.add_le_add (eqL h10) bad0)) 0 (cat (atVar C) (cat (cat (atVar v4) (atVar v9) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v4) (cat (atVar C) (atVar v9) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p14 : (c + v4) ≤ (B + v4) :=
          (show (c + v4) ≤ (B + v4) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (atVar c) (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar c) (atVar v4) (left (right rfl))) (atVar B) (right (left (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v15 := (min (B + v4) (c + v4))
        have h16 : (v15 = (c + v4)) := minR p14
        have p17 : v15 ≤ (B + v4) :=
          (show v15 ≤ (B + v4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h16)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (atVar c) (atVar v15) (left (right rfl))) (cat (cat (cat (atVar B) (atVar v4) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (atVar v15) (atVar B) (right (left rfl))) (right (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v18 := ((B + v4) - v15)
        have h19 : ((v15 + v18) = (B + v4)) := rejoin p17
        let v20 := ((c + v4) - v15)
        have h21 : ((v15 + v20) = (c + v4)) := rejoin (eqL h16)
        let y22 : Bag := ⟨o,a,w,x,A,(v7 + v15),v18,(v9 + v15),z,v20,e,u,d,f,g⟩
        have e23 : m3 y11 = y22 := by
          unfold m3
          exact rfl
        have p24 : (v7 + v15) ≤ b :=
          (show (v7 + v15) ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h8) hs1) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v7) (left (right rfl))) (atVar c) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar b) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar b) (atConst 0) (left rfl)) (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v7) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p25 : b ≤ (v7 + v15) :=
          (show b ≤ (v7 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqR h8)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (atVar b) (right (left (left rfl)))) (cat (cat (cat (atVar v7) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (left (right rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar v4) (atVar v7) (left (right rfl))) (left (right (right rfl)))) (cat (atVar b) (atVar c) (left (right rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p26 : v18 ≤ B :=
          (show v18 ≤ B from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h19)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v18) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar B) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar v15) (cat (atVar B) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v18) (atVar c) (right (left rfl))) (left (right (left (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p27 : B ≤ v18 :=
          (show B ≤ v18 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h16)) (Nat.add_le_add (eqR h19) bad0)) 0 (cat (cat (atVar c) (atVar v15) (left (right rfl))) (cat (cat (atVar B) (atVar v4) (left (right rfl))) (cat (atVar v18) (atConst 1) (left rfl)) (left (right (left rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v4) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v15) (atVar v18) (left (right rfl))) (atVar B) (right (left (left rfl)))) (right (left (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p28 : (v9 + v15) ≤ C :=
          (show (v9 + v15) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h10) hs1) (Nat.add_le_add (eqL h16) bad0)) 0 (cat (cat (cat (atVar v4) (atVar v9) (left (right rfl))) (atVar c) (right (left (left rfl)))) (cat (atVar v15) (cat (atVar C) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar C) (atConst 0) (left rfl)) (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v9) (atVar v15) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p29 : C ≤ (v9 + v15) :=
          (show C ≤ (v9 + v15) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h16)) (Nat.add_le_add (Nat.zero_le c) (eqR h10))) 0 (cat (cat (cat (cat (atVar v9) (atVar v15) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar c) (atVar v4) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar C) (right rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar C) (atVar v15) (left (right rfl))) (cat (atVar c) (cat (atVar v4) (atVar v9) (left (right rfl))) (left (right (right rfl)))) (left (right (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p30 : v20 ≤ c :=
          (show v20 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h16) (eqL h21)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v4) (left (right rfl))) (cat (atVar v15) (atVar v20) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v15) (cat (atVar c) (atVar v4) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v20) (atVar c) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p31 : c ≤ v20 :=
          (show c ≤ v20 from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le v20))) 0 (cat (atVar c) (cat (cat (atVar v20) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar c) (atVar v20) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        rw [e12,e23]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inl p13), (Or.inr hs2)⟩⟩,
            (extBag rfl rfl rfl rfl rfl (Nat.le_antisymm p24 p25) (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) rfl (Nat.le_antisymm p30 p31) rfl rfl rfl rfl rfl)⟩
      · intro hs3
        have p4 : b ≤ C :=
          (show b ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (atVar b) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar b) (atVar C) (right (left rfl))) (atConst 2) (left (left rfl))))))
        let v5 := (min C b)
        have h6 : (v5 = b) := minR p4
        let v7 := (b - v5)
        have h8 : ((v5 + v7) = b) := rejoin (eqL h6)
        have p9 : v5 ≤ C :=
          (show v5 ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (eqL h6))) 1 (cat (cat (atVar C) (atConst 1) (left rfl)) (cat (cat (atVar b) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar C) (atVar b) (left (right rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        let v10 := (C - v5)
        have h11 : ((v5 + v10) = C) := rejoin p9
        let y12 : Bag := ⟨o,a,w,x,A,v7,(B + v5),v10,z,(c + v5),e,u,d,f,g⟩
        have e13 : r3 l = y12 := by
          unfold r3
          exact rfl
        have p14 : (0 + 1) ≤ v10 :=
          (show (0 + 1) ≤ v10 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h11)) (Nat.add_le_add hs3 (eqL h6))) 0 (cat (cat (cat (atVar v10) (atConst 1) (left rfl)) (atVar C) (right (left rfl))) (cat (cat (atVar b) (atConst 1) (left rfl)) (atVar v5) (left (right rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atConst 0) (atConst 1) rfl) (cat (atVar v5) (atVar v10) (right (left rfl))) (right (right rfl))) (cat (atVar C) (atVar b) (left (right rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p15 : v7 ≤ 0 :=
          (show v7 ≤ 0 from contra (fun bad0 => (oppose (Nat.add_le_add (eqR h6) (Nat.add_le_add (eqL h8) bad0)) 0 (cat (atVar b) (cat (cat (atVar v5) (atVar v7) (left (right rfl))) (cat (atConst 0) (atConst 1) rfl) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar v5) (cat (atVar b) (atVar v7) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p16 : (c + v5) ≤ (B + v5) :=
          (show (c + v5) ≤ (B + v5) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (atVar c) (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (right rfl)))) (cat (cat (atConst 0) (cat (cat (atVar c) (atVar v5) (left (right rfl))) (atVar B) (right (left (left rfl)))) (right (right (right rfl)))) (atConst 1) (left (left (left rfl)))))))
        let v17 := (min (B + v5) (c + v5))
        have h18 : (v17 = (c + v5)) := minR p16
        have p19 : v17 ≤ (B + v5) :=
          (show v17 ≤ (B + v5) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add bad0 (Nat.zero_le B))) 0 (cat (cat (atVar c) (atVar v17) (left (right rfl))) (cat (cat (cat (atVar B) (atVar v5) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar v17) (atVar B) (right (left rfl))) (right (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        let v20 := ((B + v5) - v17)
        have h21 : ((v17 + v20) = (B + v5)) := rejoin p19
        let v22 := ((c + v5) - v17)
        have h23 : ((v17 + v22) = (c + v5)) := rejoin (eqL h18)
        let y24 : Bag := ⟨o,a,w,x,A,(v7 + v17),v20,(v10 + v17),z,v22,e,u,d,f,g⟩
        have e25 : m3 y12 = y24 := by
          unfold m3
          exact rfl
        have p26 : (v7 + v17) ≤ b :=
          (show (v7 + v17) ≤ b from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h8) hs1) (Nat.add_le_add (eqL h18) bad0)) 0 (cat (cat (cat (atVar v5) (atVar v7) (left (right rfl))) (atVar c) (right (left (left rfl)))) (cat (atVar v17) (cat (atVar b) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right (left (left rfl)))))) (cat (cat (cat (atVar b) (atConst 0) (left rfl)) (cat (cat (atVar c) (atVar v5) (left (right rfl))) (cat (atVar v7) (atVar v17) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p27 : b ≤ (v7 + v17) :=
          (show b ≤ (v7 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqR h18)) (Nat.add_le_add (Nat.zero_le c) (eqR h8))) 0 (cat (cat (cat (cat (atVar v7) (atVar v17) (right (left rfl))) (atConst 1) (left (left rfl))) (cat (atVar c) (atVar v5) (left (right rfl))) (right (left (right (left rfl))))) (cat (atConst 0) (atVar b) (right rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar b) (atVar v17) (left (right rfl))) (cat (atVar c) (cat (atVar v5) (atVar v7) (left (right rfl))) (left (right (right rfl)))) (left (right (left (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p28 : v20 ≤ B :=
          (show v20 ≤ B from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h21)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v20) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar B) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (right (left (left (left (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar B) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v20) (atVar c) (right (left rfl))) (left (right (left (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p29 : B ≤ v20 :=
          (show B ≤ v20 from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add (eqR h21) bad0)) 0 (cat (cat (atVar c) (atVar v17) (left (right rfl))) (cat (cat (atVar B) (atVar v5) (left (right rfl))) (cat (atVar v20) (atConst 1) (left rfl)) (left (right (left rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (cat (atVar v17) (atVar v20) (left (right rfl))) (atVar B) (right (left (left rfl)))) (right (left (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p30 : (v10 + v17) ≤ C :=
          (show (v10 + v17) ≤ C from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs1 (eqL h18)) (Nat.add_le_add (eqL h11) bad0)) 0 (cat (cat (atVar c) (atVar v17) (left (right rfl))) (cat (cat (atVar v5) (atVar v10) (right (left rfl))) (cat (atVar C) (atConst 1) (left rfl)) (right (left (left rfl)))) (right (left (right (left (right rfl)))))) (cat (cat (cat (atConst 0) (cat (atVar c) (atVar v5) (left (right rfl))) (right (right rfl))) (cat (atVar C) (cat (atVar v10) (atVar v17) (left (right rfl))) (left (right (right rfl)))) (right (left (right (right (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p31 : C ≤ (v10 + v17) :=
          (show C ≤ (v10 + v17) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqR h11)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (atVar C) (right (left (left rfl)))) (cat (cat (cat (atVar v10) (atVar v17) (left (right rfl))) (atConst 1) (left (left rfl))) (atConst 0) (left (left rfl))) (left (left (right (right (left rfl)))))) (cat (cat (cat (atVar v17) (cat (atVar v5) (atVar v10) (right (left rfl))) (right (left (right rfl)))) (cat (atVar C) (atVar c) (left (right rfl))) (right (right (left (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        have p32 : v22 ≤ c :=
          (show v22 ≤ c from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h18) (eqL h23)) (Nat.add_le_add bad0 (Nat.zero_le c))) 0 (cat (cat (cat (atVar c) (atVar v5) (left (right rfl))) (cat (atVar v17) (atVar v22) (left (right rfl))) (left (right (right (left rfl))))) (cat (cat (atVar c) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (both (left (left (left rfl))))) (cat (cat (cat (atVar v17) (cat (atVar c) (atVar v5) (left (right rfl))) (right (left (right rfl)))) (cat (atVar v22) (atVar c) (right (left rfl))) (both (left (right (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
        have p33 : c ≤ v22 :=
          (show c ≤ v22 from contra (fun bad0 => (oppose (Nat.add_le_add hs1 (Nat.add_le_add bad0 (Nat.zero_le v22))) 0 (cat (atVar c) (cat (cat (atVar v22) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 0) (cat (atVar c) (atVar v22) (left (right rfl))) (right (right rfl))) (atConst 1) (left (left rfl))))))
        rw [e13,e25]
        exact ⟨⟨(Nat.le_antisymm (eqL hyp.1) (Nat.zero_le (((d + e) + f) + g))), ⟨(Or.inr p15), (Or.inr hs2)⟩⟩,
            (extBag rfl rfl rfl rfl rfl (Nat.le_antisymm p26 p27) (Nat.le_antisymm p28 p29) (Nat.le_antisymm p30 p31) rfl (Nat.le_antisymm p32 p33) rfl rfl rfl rfl rfl)⟩

#print axioms revMove3

end WidthFive
