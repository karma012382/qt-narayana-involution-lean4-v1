import WidthFive.Arcs

namespace WidthFive
open Cert
set_option linter.unusedVariables false
set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

theorem makeArcs (l : Box) (hyp : Good l) :
    Part (links l) ∧ coords (links l) = l ∧ (links l).n = l.h + 4 ∧ arcSkip (links l) = skip l := by
  let x := l.x
  let y := l.y
  let z := l.z
  let v := l.v
  let p := l.p
  let q := l.q
  let r := l.r
  let s := l.s
  let h := l.h
  refine altLe ((y + 2) + 1) (p + 1) ?_ ?_
  · intro hs1
    refine altLe ((z + 3) + 1) (p + 1) ?_ ?_
    · intro hs2
      refine altLe ((v + 4) + 1) (p + 1) ?_ ?_
      · intro hs3
        let y4 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(s + 4),(r + 3),(q + 2),(p + 1),(h + 4)⟩
        have e5 : links l = y4 := by
          unfold links
          exact (ifL hs1 (ifL hs2 (ifL hs3 rfl)))
        have p6 : 1 ≤ (x + 1) :=
          (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
        have p7 : ((x + 1) + 1) ≤ (y + 2) :=
          (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p8 : ((y + 2) + 1) ≤ (z + 3) :=
          (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p9 : ((z + 3) + 1) ≤ (v + 4) :=
          (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p10 : ((x + 1) + 1) ≤ (s + 4) :=
          (show ((x + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.1 hyp.2.2.2.2.2.2.2.1))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (cat (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
        have p11 : ((y + 2) + 1) ≤ (r + 3) :=
          (show ((y + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1)) (Nat.add_le_add hs3 (Nat.add_le_add hyp.2.2.1 hyp.2.1))) 4 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atVar y) (right (left rfl))) (left (right (right rfl)))) (left (left (left (right (right (right rfl))))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar v) (atVar z) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (left (right rfl))))))) (atConst 5) (left (left (left (left (left (left rfl))))))))))
        have p12 : ((z + 3) + 1) ≤ (q + 2) :=
          (show ((z + 3) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs3 hyp.2.2.1)) 2 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v) (left (right rfl))) (right (left (right (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p13 : (s + 4) ≤ (h + 4) :=
          (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p14 : (r + 3) ≤ (h + 4) :=
          (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p15 : (q + 2) ≤ (h + 4) :=
          (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1) (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 2 (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atVar s) (atVar r) (right (left rfl))) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p16 : (p + 1) ≤ (h + 4) :=
          (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1) (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1))) 3 (cat (cat (atVar q) (atVar p) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
        have p17 : ((y + 2) + 1) ≤ (s + 4) :=
          (show ((y + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.1 hs1))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
        have p18 : ((r + 3) + 1) ≤ (s + 4) :=
          (show ((r + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p19 : ((z + 3) + 1) ≤ (s + 4) :=
          (show ((z + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.1 hs2))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
        have p20 : ((q + 2) + 1) ≤ (s + 4) :=
          (show ((q + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 bad0)) 1 (cat (atVar r) (cat (atVar q) (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar s) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p21 : ((v + 4) + 1) ≤ (s + 4) :=
          (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p22 : ((p + 1) + 1) ≤ (s + 4) :=
          (show ((p + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1) (Nat.add_le_add bad0 hyp.2.2.2.2.2.1)) 2 (cat (cat (atVar q) (atVar p) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (left (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p23 : ((z + 3) + 1) ≤ (r + 3) :=
          (show ((z + 3) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add hs3 hyp.2.2.1))) 3 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
        have p24 : ((q + 2) + 1) ≤ (r + 3) :=
          (show ((q + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.1 bad0) 0 (cat (atVar q) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p25 : ((v + 4) + 1) ≤ (r + 3) :=
          (show ((v + 4) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1) (Nat.add_le_add hs3 bad0)) 2 (cat (cat (atVar q) (atVar p) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p26 : ((p + 1) + 1) ≤ (r + 3) :=
          (show ((p + 1) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.1 bad0)) 1 (cat (atVar q) (cat (atVar p) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar r) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p27 : ((v + 4) + 1) ≤ (q + 2) :=
          (show ((v + 4) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.1 hs3)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p28 : ((p + 1) + 1) ≤ (q + 2) :=
          (show ((p + 1) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.1 bad0) 0 (cat (atVar p) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        let v29 := ((x + 1) - 1)
        have h30 : ((1 + v29) = (x + 1)) := rejoin p6
        have p31 : 2 ≤ (y + 2) :=
          (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
        let v32 := ((y + 2) - 2)
        have h33 : ((2 + v32) = (y + 2)) := rejoin p31
        have p34 : 3 ≤ (z + 3) :=
          (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
        let v35 := ((z + 3) - 3)
        have h36 : ((3 + v35) = (z + 3)) := rejoin p34
        have p37 : 4 ≤ (v + 4) :=
          (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
        let v38 := ((v + 4) - 4)
        have h39 : ((4 + v38) = (v + 4)) := rejoin p37
        have p40 : 1 ≤ (p + 1) :=
          (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (Nat.zero_le v))) 4 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v) (left (right rfl))) (right (right rfl))) (atConst 5) (left (left rfl))))))
        let v41 := ((p + 1) - 1)
        have h42 : ((1 + v41) = (p + 1)) := rejoin p40
        have p43 : 2 ≤ (q + 2) :=
          (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs3 (Nat.zero_le v))) 4 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (right rfl)))) (cat (cat (cat (atConst 2) (atVar q) (right rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (atConst 5) (left (left (left rfl)))))))
        let v44 := ((q + 2) - 2)
        have h45 : ((2 + v44) = (q + 2)) := rejoin p43
        have p46 : 3 ≤ (r + 3) :=
          (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add hs3 (Nat.zero_le v)))) 4 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 3) (atVar r) (right rfl)) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right rfl))))) (atConst 5) (left (left (left (left rfl))))))))
        let v47 := ((r + 3) - 3)
        have h48 : ((3 + v47) = (r + 3)) := rejoin p46
        have p49 : 4 ≤ (s + 4) :=
          (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le s)) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar s) (right rfl)) (atConst 1) (left rfl)))))
        let v50 := ((s + 4) - 4)
        have h51 : ((4 + v50) = (s + 4)) := rejoin p49
        have p52 : 4 ≤ (h + 4) :=
          (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
        let v53 := ((h + 4) - 4)
        have h54 : ((4 + v53) = (h + 4)) := rejoin p52
        let y55 : Box := ⟨v29,v32,v35,v38,v41,v44,v47,v50,v53⟩
        have e56 : coords y4 = y55 := by
          unfold coords
          exact (ifL p17 (ifL p23 (ifL p27 rfl)))
        have p57 : v29 ≤ x :=
          (show v29 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h30) bad0) 0 (cat (cat (atConst 1) (atVar v29) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v29) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p58 : x ≤ v29 :=
          (show x ≤ v29 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h30)) 0 (cat (cat (atVar v29) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v29) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p59 : v32 ≤ y :=
          (show v32 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h33) bad0) 0 (cat (cat (atConst 2) (atVar v32) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v32) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p60 : y ≤ v32 :=
          (show y ≤ v32 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h33)) 0 (cat (cat (atVar v32) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v32) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p61 : v35 ≤ z :=
          (show v35 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h36) bad0) 0 (cat (cat (atConst 3) (atVar v35) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v35) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p62 : z ≤ v35 :=
          (show z ≤ v35 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h36)) 0 (cat (cat (atVar v35) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v35) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p63 : v38 ≤ v :=
          (show v38 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h39) bad0) 0 (cat (cat (atConst 4) (atVar v38) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v38) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p64 : v ≤ v38 :=
          (show v ≤ v38 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h39)) 0 (cat (cat (atVar v38) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v38) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p65 : v41 ≤ p :=
          (show v41 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h42) bad0) 0 (cat (cat (atConst 1) (atVar v41) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v41) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p66 : p ≤ v41 :=
          (show p ≤ v41 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h42)) 0 (cat (cat (atVar v41) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v41) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p67 : v44 ≤ q :=
          (show v44 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h45) bad0) 0 (cat (cat (atConst 2) (atVar v44) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v44) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p68 : q ≤ v44 :=
          (show q ≤ v44 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h45)) 0 (cat (cat (atVar v44) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v44) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p69 : v47 ≤ r :=
          (show v47 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h48) bad0) 0 (cat (cat (atConst 3) (atVar v47) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v47) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p70 : r ≤ v47 :=
          (show r ≤ v47 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h48)) 0 (cat (cat (atVar v47) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v47) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p71 : v50 ≤ s :=
          (show v50 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h51) bad0) 0 (cat (cat (atConst 4) (atVar v50) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v50) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p72 : s ≤ v50 :=
          (show s ≤ v50 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h51)) 0 (cat (cat (atVar v50) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v50) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p73 : v53 ≤ h :=
          (show v53 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h54) bad0) 0 (cat (cat (atConst 4) (atVar v53) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v53) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p74 : h ≤ v53 :=
          (show h ≤ v53 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h54)) 0 (cat (cat (atVar v53) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v53) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        let v75 := ((s + 4) - ((x + 1) + 1))
        have h76 : ((((x + 1) + 1) + v75) = (s + 4)) := rejoin p10
        let v77 := ((r + 3) - ((y + 2) + 1))
        have h78 : ((((y + 2) + 1) + v77) = (r + 3)) := rejoin p11
        let v79 := ((q + 2) - ((z + 3) + 1))
        have h80 : ((((z + 3) + 1) + v79) = (q + 2)) := rejoin p12
        let v81 := ((p + 1) - ((v + 4) + 1))
        have h82 : ((((v + 4) + 1) + v81) = (p + 1)) := rejoin hs3
        let v83 := (p - (x + 1))
        have h84 : (((x + 1) + v83) = p) := rejoin hyp.2.2.2.2.2.2.2.1
        let v85 := (q - (y + 1))
        have h86 : (((y + 1) + v85) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
        let v87 := (r - (z + 1))
        have h88 : (((z + 1) + v87) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
        let v89 := (s - (v + 1))
        have h90 : (((v + 1) + v89) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
        have p91 : (((v75 + v77) + v79) + v81) ≤ (((v83 + v85) + v87) + v89) :=
          (show (((v75 + v77) + v79) + v81) ≤ (((v83 + v85) + v87) + v89) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h88) (eqR h90)) (Nat.add_le_add (eqL h82) (eqL h80))) (Nat.add_le_add (Nat.add_le_add (eqL h78) (eqL h76)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h84) (eqR h86))))) 0 (cat (cat (cat (atVar r) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v81) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (left (right (left (right rfl))))) (left (left (right (right (right (right rfl))))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (right (left rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (cat (atVar v83) (atVar v85) (left (right rfl))) (atVar v87) (left (left (right rfl)))) (atVar v89) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atVar p) (atVar q) (left (right rfl))) (right (right (left (left (left (left rfl))))))) (right (right (left (left (right (right (right (right (left (left rfl))))))))))) (right (right (left (left (left (right (right (left (left (right (right (right (right (right (right (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v87) (right (left rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v89) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (left (right rfl))) (right (right (left (left (left (left rfl))))))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v75) (atVar v77) (left (right rfl))) (atVar v79) (left (left (right rfl)))) (atVar v81) (left (left (left (right rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v85) (right (left rfl))) (left (right (left (right rfl))))) (left (left (left (left (right (right (right (right rfl))))))))) (left (left (right (right (right (right (right (right (right (right rfl))))))))))) (left (left (right (right (left (right (right (right (right (right (right (left (left (right (right (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
        have p92 : (((v83 + v85) + v87) + v89) ≤ (((v75 + v77) + v79) + v81) :=
          (show (((v83 + v85) + v87) + v89) ≤ (((v75 + v77) + v79) + v81) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h80) (eqL h90)) (Nat.add_le_add (eqL h88) (eqL h86))) (Nat.add_le_add (Nat.add_le_add (eqL h84) bad0) (Nat.add_le_add (eqR h76) (Nat.add_le_add (eqR h78) (eqR h82))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v89) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v87) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v85) (right (left rfl))) (right (left (right (left rfl))))) (left (left (right (right (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (cat (cat (cat (cat (atVar v75) (atVar v77) (left (right rfl))) (atVar v79) (left (left (right rfl)))) (atVar v81) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (right (right (right (right (left (left rfl))))))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left (left (left (left (left rfl)))))))))) (right (left (right (right (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (atVar s) (right (left (left rfl)))) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left (left (left rfl)))))) (cat (cat (atVar p) (cat (cat (cat (atVar v83) (atVar v85) (left (right rfl))) (atVar v87) (left (left (right rfl)))) (atVar v89) (left (left (left (right rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v81) (left (right rfl))) (right (left (right (left rfl))))) (right (left (right (right (left (right rfl))))))) (left (right (right (right (right (left (left (left (left (right (right rfl)))))))))))) (right (left (left (left (right (right (right (left (right (right (right (right (right (right (right (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
        rw [e5,e56]
        exact ⟨⟨p6, ⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨hs3, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨(Or.inr p18), ⟨(Or.inr p20), ⟨(Or.inr p22), ⟨(Or.inr p24), ⟨(Or.inr p26), (Or.inr p28)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
            (extBox (Nat.le_antisymm p57 p58) (Nat.le_antisymm p59 p60) (Nat.le_antisymm p61 p62) (Nat.le_antisymm p63 p64) (Nat.le_antisymm p65 p66) (Nat.le_antisymm p67 p68) (Nat.le_antisymm p69 p70) (Nat.le_antisymm p71 p72) (Nat.le_antisymm p73 p74)),
            rfl,
            (Nat.le_antisymm p91 p92)⟩
      · intro hs3
        refine altLe ((v + 4) + 1) (q + 2) ?_ ?_
        · intro hs4
          let y5 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(s + 4),(r + 3),(p + 1),(q + 2),(h + 4)⟩
          have e6 : links l = y5 := by
            unfold links
            exact (ifL hs1 (ifL hs2 (ifR (noLe hs3) (ifL hs4 rfl))))
          have p7 : 1 ≤ (x + 1) :=
            (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
          have p8 : ((x + 1) + 1) ≤ (y + 2) :=
            (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p9 : ((y + 2) + 1) ≤ (z + 3) :=
            (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p10 : ((z + 3) + 1) ≤ (v + 4) :=
            (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p11 : ((x + 1) + 1) ≤ (s + 4) :=
            (show ((x + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) (Nat.add_le_add (Nat.add_le_add hs4 hyp.2.2.1) (Nat.add_le_add hyp.2.1 hyp.1))) 5 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (atVar y) (atVar x) (right (left rfl))) (left (right (right (left rfl))))) (left (left (left (right (right (right (right rfl)))))))) (cat (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (cat (atVar z) (atVar y) (right (left rfl))) (left (left (right (right rfl))))) (right (left (left (right (left (right (right rfl)))))))) (atConst 6) (left (left (left (left (left (left (left rfl)))))))))))
          have p12 : ((y + 2) + 1) ≤ (r + 3) :=
            (show ((y + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 hs1)) 2 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p13 : (s + 4) ≤ (h + 4) :=
            (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p14 : (r + 3) ≤ (h + 4) :=
            (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p15 : (p + 1) ≤ (h + 4) :=
            (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1))) 3 (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (cat (cat (cat (atVar s) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
          have p16 : (q + 2) ≤ (h + 4) :=
            (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1) (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 2 (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atVar s) (atVar r) (right (left rfl))) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p17 : ((y + 2) + 1) ≤ (s + 4) :=
            (show ((y + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) (Nat.add_le_add hs4 (Nat.add_le_add hyp.2.2.1 hyp.2.1))) 4 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atVar y) (right (left rfl))) (left (right (right rfl)))) (left (left (left (right (right (right rfl))))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left rfl)))) (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar v) (atVar z) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (left (right rfl))))))) (atConst 5) (left (left (left (left (left (left rfl))))))))))
          have p18 : ((r + 3) + 1) ≤ (s + 4) :=
            (show ((r + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p19 : ((z + 3) + 1) ≤ (s + 4) :=
            (show ((z + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hs4 hyp.2.2.1))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
          have p20 : ((p + 1) + 1) ≤ (s + 4) :=
            (show ((p + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 bad0)) 2 (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atVar s) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p21 : ((v + 4) + 1) ≤ (s + 4) :=
            (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 hs4)) 2 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p22 : ((q + 2) + 1) ≤ (s + 4) :=
            (show ((q + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 bad0)) 1 (cat (atVar r) (cat (atVar q) (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar s) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p23 : ((z + 3) + 1) ≤ (r + 3) :=
            (show ((z + 3) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p24 : ((p + 1) + 1) ≤ (r + 3) :=
            (show ((p + 1) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add bad0 hyp.2.2.2.2.1)) 1 (cat (atVar p) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (left (right (right rfl)))) (cat (cat (atVar q) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar r) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p25 : ((v + 4) + 1) ≤ (r + 3) :=
            (show ((v + 4) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hs4)) 1 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p26 : ((q + 2) + 1) ≤ (r + 3) :=
            (show ((q + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar r) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p27 : (p + 1) ≤ (v + 4) :=
            (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          let v28 := ((x + 1) - 1)
          have h29 : ((1 + v28) = (x + 1)) := rejoin p7
          have p30 : 2 ≤ (y + 2) :=
            (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
          let v31 := ((y + 2) - 2)
          have h32 : ((2 + v31) = (y + 2)) := rejoin p30
          have p33 : 3 ≤ (z + 3) :=
            (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
          let v34 := ((z + 3) - 3)
          have h35 : ((3 + v34) = (z + 3)) := rejoin p33
          have p36 : 4 ≤ (v + 4) :=
            (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
          let v37 := ((v + 4) - 4)
          have h38 : ((4 + v37) = (v + 4)) := rejoin p36
          have p39 : 1 ≤ (p + 1) :=
            (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs2 (Nat.zero_le z))) 3 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 4) (left (left rfl))))))
          let v40 := ((p + 1) - 1)
          have h41 : ((1 + v40) = (p + 1)) := rejoin p39
          have p42 : 2 ≤ (q + 2) :=
            (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs4 (Nat.zero_le v))) 3 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 2) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (right rfl))) (atConst 4) (left (left rfl))))))
          let v43 := ((q + 2) - 2)
          have h44 : ((2 + v43) = (q + 2)) := rejoin p42
          have p45 : 3 ≤ (r + 3) :=
            (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le r)) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar r) (right rfl)) (atConst 1) (left rfl)))))
          let v46 := ((r + 3) - 3)
          have h47 : ((3 + v46) = (r + 3)) := rejoin p45
          have p48 : 4 ≤ (s + 4) :=
            (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hs4 (Nat.zero_le v)))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 4) (atVar s) (right rfl)) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
          let v49 := ((s + 4) - 4)
          have h50 : ((4 + v49) = (s + 4)) := rejoin p48
          have p51 : 4 ≤ (h + 4) :=
            (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
          let v52 := ((h + 4) - 4)
          have h53 : ((4 + v52) = (h + 4)) := rejoin p51
          let y54 : Box := ⟨v28,v31,v34,v37,v40,v43,v46,v49,v52⟩
          have e55 : coords y5 = y54 := by
            unfold coords
            exact (ifL p17 (ifL p23 (ifR (noLe hs3) (ifL p25 rfl))))
          have p56 : v28 ≤ x :=
            (show v28 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h29) bad0) 0 (cat (cat (atConst 1) (atVar v28) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v28) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p57 : x ≤ v28 :=
            (show x ≤ v28 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h29)) 0 (cat (cat (atVar v28) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v28) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p58 : v31 ≤ y :=
            (show v31 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h32) bad0) 0 (cat (cat (atConst 2) (atVar v31) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v31) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p59 : y ≤ v31 :=
            (show y ≤ v31 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h32)) 0 (cat (cat (atVar v31) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v31) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p60 : v34 ≤ z :=
            (show v34 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h35) bad0) 0 (cat (cat (atConst 3) (atVar v34) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v34) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p61 : z ≤ v34 :=
            (show z ≤ v34 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h35)) 0 (cat (cat (atVar v34) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v34) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p62 : v37 ≤ v :=
            (show v37 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h38) bad0) 0 (cat (cat (atConst 4) (atVar v37) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v37) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p63 : v ≤ v37 :=
            (show v ≤ v37 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h38)) 0 (cat (cat (atVar v37) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v37) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p64 : v40 ≤ p :=
            (show v40 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h41) bad0) 0 (cat (cat (atConst 1) (atVar v40) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v40) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p65 : p ≤ v40 :=
            (show p ≤ v40 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h41)) 0 (cat (cat (atVar v40) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v40) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p66 : v43 ≤ q :=
            (show v43 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h44) bad0) 0 (cat (cat (atConst 2) (atVar v43) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v43) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p67 : q ≤ v43 :=
            (show q ≤ v43 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h44)) 0 (cat (cat (atVar v43) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v43) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p68 : v46 ≤ r :=
            (show v46 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h47) bad0) 0 (cat (cat (atConst 3) (atVar v46) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v46) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p69 : r ≤ v46 :=
            (show r ≤ v46 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h47)) 0 (cat (cat (atVar v46) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v46) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p70 : v49 ≤ s :=
            (show v49 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h50) bad0) 0 (cat (cat (atConst 4) (atVar v49) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v49) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p71 : s ≤ v49 :=
            (show s ≤ v49 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h50)) 0 (cat (cat (atVar v49) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v49) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p72 : v52 ≤ h :=
            (show v52 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h53) bad0) 0 (cat (cat (atConst 4) (atVar v52) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v52) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p73 : h ≤ v52 :=
            (show h ≤ v52 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h53)) 0 (cat (cat (atVar v52) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v52) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          let v74 := ((s + 4) - ((x + 1) + 1))
          have h75 : ((((x + 1) + 1) + v74) = (s + 4)) := rejoin p11
          let v76 := ((r + 3) - ((y + 2) + 1))
          have h77 : ((((y + 2) + 1) + v76) = (r + 3)) := rejoin p12
          let v78 := ((p + 1) - ((z + 3) + 1))
          have h79 : ((((z + 3) + 1) + v78) = (p + 1)) := rejoin hs2
          let v80 := ((q + 2) - ((v + 4) + 1))
          have h81 : ((((v + 4) + 1) + v80) = (q + 2)) := rejoin hs4
          let v82 := (p - (x + 1))
          have h83 : (((x + 1) + v82) = p) := rejoin hyp.2.2.2.2.2.2.2.1
          let v84 := (q - (y + 1))
          have h85 : (((y + 1) + v84) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
          let v86 := (r - (z + 1))
          have h87 : (((z + 1) + v86) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
          let v88 := (s - (v + 1))
          have h89 : (((v + 1) + v88) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
          have p90 : (((v74 + v76) + v78) + v80) ≤ (((v82 + v84) + v86) + v88) :=
            (show (((v74 + v76) + v78) + v80) ≤ (((v82 + v84) + v86) + v88) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h87) (eqR h89)) (Nat.add_le_add (eqL h81) (eqL h79))) (Nat.add_le_add (Nat.add_le_add (eqL h77) (eqL h75)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h83) (eqR h85))))) 0 (cat (cat (cat (atVar r) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v80) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (left (right (left (right rfl))))) (left (left (right (right (right (right rfl))))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (cat (atVar v82) (atVar v84) (left (right rfl))) (atVar v86) (left (left (right rfl)))) (atVar v88) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atVar p) (atVar q) (left (right rfl))) (right (right (left (left (left (left rfl))))))) (right (right (left (left (right (right (right (right (left (left rfl))))))))))) (right (right (left (left (left (right (right (left (left (right (right (right (right (right (right (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v86) (right (left rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v88) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v74) (atVar v76) (left (right rfl))) (atVar v78) (left (left (right rfl)))) (atVar v80) (left (left (left (right rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (left (right (left (right rfl))))) (left (left (left (left (right (right (right (right rfl))))))))) (left (left (right (right (right (right (right (right (right (right rfl))))))))))) (left (left (right (right (left (right (right (right (right (right (right (left (left (right (right (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          have p91 : (((v82 + v84) + v86) + v88) ≤ (((v74 + v76) + v78) + v80) :=
            (show (((v82 + v84) + v86) + v88) ≤ (((v74 + v76) + v78) + v80) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h81) (eqL h89)) (Nat.add_le_add (eqL h87) (eqL h85))) (Nat.add_le_add (Nat.add_le_add (eqL h83) bad0) (Nat.add_le_add (eqR h75) (Nat.add_le_add (eqR h77) (eqR h79))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v88) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v86) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (right (left (right (left rfl))))) (left (left (right (right (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (cat (cat (atVar v74) (atVar v76) (left (right rfl))) (atVar v78) (left (left (right rfl)))) (atVar v80) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (right (right (right (right (left (left rfl))))))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left (left (left (left (left rfl)))))))))) (right (left (right (right (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v80) (left (right rfl))) (atVar s) (right (left (left rfl)))) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left (left (left rfl)))))) (cat (cat (atVar p) (cat (cat (cat (atVar v82) (atVar v84) (left (right rfl))) (atVar v86) (left (left (right rfl)))) (atVar v88) (left (left (left (right rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (left (right (right rfl))))))) (left (right (right (right (left (left (left (left (right (right (right rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          rw [e6,e55]
          exact ⟨⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨hs2, ⟨hs4, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨(Or.inr p18), ⟨(Or.inr p20), ⟨(Or.inr p22), ⟨(Or.inr p24), ⟨(Or.inr p26), (Or.inl p27)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
              (extBox (Nat.le_antisymm p56 p57) (Nat.le_antisymm p58 p59) (Nat.le_antisymm p60 p61) (Nat.le_antisymm p62 p63) (Nat.le_antisymm p64 p65) (Nat.le_antisymm p66 p67) (Nat.le_antisymm p68 p69) (Nat.le_antisymm p70 p71) (Nat.le_antisymm p72 p73)),
              rfl,
              (Nat.le_antisymm p90 p91)⟩
        · intro hs4
          refine altLe ((v + 4) + 1) (r + 3) ?_ ?_
          · intro hs5
            let y6 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(s + 4),(q + 2),(p + 1),(r + 3),(h + 4)⟩
            have e7 : links l = y6 := by
              unfold links
              exact (ifL hs1 (ifL hs2 (ifR (noLe hs3) (ifR (noLe hs4) (ifL hs5 rfl)))))
            have p8 : 1 ≤ (x + 1) :=
              (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
            have p9 : ((x + 1) + 1) ≤ (y + 2) :=
              (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p10 : ((y + 2) + 1) ≤ (z + 3) :=
              (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p11 : ((z + 3) + 1) ≤ (v + 4) :=
              (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs4) (Nat.add_le_add hyp.2.2.2.1 hs2)) 1 (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 2) (left (left (left (left rfl))))))))
            have p12 : ((x + 1) + 1) ≤ (s + 4) :=
              (show ((x + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.1 hyp.2.2.2.2.2.2.2.1))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (cat (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
            have p13 : ((y + 2) + 1) ≤ (q + 2) :=
              (show ((y + 2) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs2 hyp.2.1)) 2 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar y) (right (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (left (left (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p14 : (s + 4) ≤ (h + 4) :=
              (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p15 : (q + 2) ≤ (h + 4) :=
              (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p16 : (p + 1) ≤ (h + 4) :=
              (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hs5 hs3))) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right rfl)))) (left (right (right (left (right rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (left (left (right (right (right rfl)))))) (atConst 3) (left (left (left (left (left rfl)))))))))
            have p17 : (r + 3) ≤ (h + 4) :=
              (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p18 : ((y + 2) + 1) ≤ (s + 4) :=
              (show ((y + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p19 : ((q + 2) + 1) ≤ (s + 4) :=
              (show ((q + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 1 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p20 : ((z + 3) + 1) ≤ (s + 4) :=
              (show ((z + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p21 : ((p + 1) + 1) ≤ (s + 4) :=
              (show ((p + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hs5 hs3)) 1 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (right (left (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
            have p22 : ((v + 4) + 1) ≤ (s + 4) :=
              (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p23 : ((r + 3) + 1) ≤ (s + 4) :=
              (show ((r + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p24 : ((z + 3) + 1) ≤ (q + 2) :=
              (show ((z + 3) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.1 hs2)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p25 : ((p + 1) + 1) ≤ (q + 2) :=
              (show ((p + 1) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.1 bad0) 0 (cat (atVar p) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p26 : (q + 2) ≤ (v + 4) :=
              (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs4 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p27 : (p + 1) ≤ (v + 4) :=
              (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs4 (Nat.add_le_add hyp.2.2.2.1 bad0)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
            let v28 := ((x + 1) - 1)
            have h29 : ((1 + v28) = (x + 1)) := rejoin p8
            have p30 : 2 ≤ (y + 2) :=
              (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
            let v31 := ((y + 2) - 2)
            have h32 : ((2 + v31) = (y + 2)) := rejoin p30
            have p33 : 3 ≤ (z + 3) :=
              (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
            let v34 := ((z + 3) - 3)
            have h35 : ((3 + v34) = (z + 3)) := rejoin p33
            have p36 : 4 ≤ (v + 4) :=
              (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs4) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add hs2 (Nat.zero_le z)))) 1 (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 4) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (right rfl)) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
            let v37 := ((v + 4) - 4)
            have h38 : ((4 + v37) = (v + 4)) := rejoin p36
            have p39 : 1 ≤ (p + 1) :=
              (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs2 (Nat.zero_le z))) 3 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 4) (left (left rfl))))))
            let v40 := ((p + 1) - 1)
            have h41 : ((1 + v40) = (p + 1)) := rejoin p39
            have p42 : 2 ≤ (q + 2) :=
              (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs2 (Nat.zero_le z))) 3 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (right rfl)))) (cat (cat (cat (atConst 2) (atVar q) (right rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (left (right rfl)))) (atConst 4) (left (left (left rfl)))))))
            let v43 := ((q + 2) - 2)
            have h44 : ((2 + v43) = (q + 2)) := rejoin p42
            have p45 : 3 ≤ (r + 3) :=
              (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add hs2 (Nat.zero_le z)))) 3 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 3) (atVar r) (right rfl)) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
            let v46 := ((r + 3) - 3)
            have h47 : ((3 + v46) = (r + 3)) := rejoin p45
            have p48 : 4 ≤ (s + 4) :=
              (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le s)) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar s) (right rfl)) (atConst 1) (left rfl)))))
            let v49 := ((s + 4) - 4)
            have h50 : ((4 + v49) = (s + 4)) := rejoin p48
            have p51 : 4 ≤ (h + 4) :=
              (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
            let v52 := ((h + 4) - 4)
            have h53 : ((4 + v52) = (h + 4)) := rejoin p51
            let y54 : Box := ⟨v28,v31,v34,v37,v40,v43,v46,v49,v52⟩
            have e55 : coords y6 = y54 := by
              unfold coords
              exact (ifL p18 (ifL p24 (ifR (noLe hs3) (ifR (noLe hs4) (ifL p22 rfl)))))
            have p56 : v28 ≤ x :=
              (show v28 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h29) bad0) 0 (cat (cat (atConst 1) (atVar v28) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v28) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p57 : x ≤ v28 :=
              (show x ≤ v28 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h29)) 0 (cat (cat (atVar v28) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v28) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p58 : v31 ≤ y :=
              (show v31 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h32) bad0) 0 (cat (cat (atConst 2) (atVar v31) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v31) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p59 : y ≤ v31 :=
              (show y ≤ v31 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h32)) 0 (cat (cat (atVar v31) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v31) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p60 : v34 ≤ z :=
              (show v34 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h35) bad0) 0 (cat (cat (atConst 3) (atVar v34) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v34) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p61 : z ≤ v34 :=
              (show z ≤ v34 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h35)) 0 (cat (cat (atVar v34) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v34) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p62 : v37 ≤ v :=
              (show v37 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h38) bad0) 0 (cat (cat (atConst 4) (atVar v37) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v37) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p63 : v ≤ v37 :=
              (show v ≤ v37 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h38)) 0 (cat (cat (atVar v37) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v37) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p64 : v40 ≤ p :=
              (show v40 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h41) bad0) 0 (cat (cat (atConst 1) (atVar v40) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v40) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p65 : p ≤ v40 :=
              (show p ≤ v40 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h41)) 0 (cat (cat (atVar v40) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v40) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p66 : v43 ≤ q :=
              (show v43 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h44) bad0) 0 (cat (cat (atConst 2) (atVar v43) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v43) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p67 : q ≤ v43 :=
              (show q ≤ v43 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h44)) 0 (cat (cat (atVar v43) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v43) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p68 : v46 ≤ r :=
              (show v46 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h47) bad0) 0 (cat (cat (atConst 3) (atVar v46) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v46) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p69 : r ≤ v46 :=
              (show r ≤ v46 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h47)) 0 (cat (cat (atVar v46) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v46) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p70 : v49 ≤ s :=
              (show v49 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h50) bad0) 0 (cat (cat (atConst 4) (atVar v49) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v49) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p71 : s ≤ v49 :=
              (show s ≤ v49 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h50)) 0 (cat (cat (atVar v49) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v49) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p72 : v52 ≤ h :=
              (show v52 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h53) bad0) 0 (cat (cat (atConst 4) (atVar v52) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v52) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p73 : h ≤ v52 :=
              (show h ≤ v52 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h53)) 0 (cat (cat (atVar v52) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v52) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            let v74 := ((s + 4) - ((x + 1) + 1))
            have h75 : ((((x + 1) + 1) + v74) = (s + 4)) := rejoin p12
            let v76 := ((q + 2) - ((y + 2) + 1))
            have h77 : ((((y + 2) + 1) + v76) = (q + 2)) := rejoin p13
            let v78 := ((p + 1) - ((z + 3) + 1))
            have h79 : ((((z + 3) + 1) + v78) = (p + 1)) := rejoin hs2
            let v80 := ((r + 3) - ((v + 4) + 1))
            have h81 : ((((v + 4) + 1) + v80) = (r + 3)) := rejoin hs5
            let v82 := (p - (x + 1))
            have h83 : (((x + 1) + v82) = p) := rejoin hyp.2.2.2.2.2.2.2.1
            let v84 := (q - (y + 1))
            have h85 : (((y + 1) + v84) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
            let v86 := (r - (z + 1))
            have h87 : (((z + 1) + v86) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
            let v88 := (s - (v + 1))
            have h89 : (((v + 1) + v88) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
            have p90 : (((v74 + v76) + v78) + v80) ≤ (((v82 + v84) + v86) + v88) :=
              (show (((v74 + v76) + v78) + v80) ≤ (((v82 + v84) + v86) + v88) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h87) (eqR h89)) (Nat.add_le_add (eqL h81) (eqL h79))) (Nat.add_le_add (Nat.add_le_add (eqL h77) (eqL h75)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h83) (eqR h85))))) 0 (cat (cat (cat (atVar r) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v80) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (left (right (left (right rfl))))) (left (left (right (right (right (right rfl))))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (cat (atVar v82) (atVar v84) (left (right rfl))) (atVar v86) (left (left (right rfl)))) (atVar v88) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atVar p) (atVar q) (left (right rfl))) (right (right (left (left (left (left rfl))))))) (right (right (left (left (right (right (right (right (left (left rfl))))))))))) (right (right (left (left (left (right (right (left (left (right (right (right (right (right (right (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v86) (right (left rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v88) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v74) (atVar v76) (left (right rfl))) (atVar v78) (left (left (right rfl)))) (atVar v80) (left (left (left (right rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (left (right (left (right rfl))))) (left (left (left (left (right (right (right (right rfl))))))))) (left (left (right (right (right (right (right (right (right (right rfl))))))))))) (left (right (left (right (left (right (right (right (right (right (right (left (left (right (right (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
            have p91 : (((v82 + v84) + v86) + v88) ≤ (((v74 + v76) + v78) + v80) :=
              (show (((v82 + v84) + v86) + v88) ≤ (((v74 + v76) + v78) + v80) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h81) (eqL h89)) (Nat.add_le_add (eqL h87) (eqL h85))) (Nat.add_le_add (Nat.add_le_add (eqL h83) bad0) (Nat.add_le_add (eqR h75) (Nat.add_le_add (eqR h77) (eqR h79))))) 0 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v88) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v86) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (right (left (right (left rfl))))) (left (left (right (right (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (cat (cat (atVar v74) (atVar v76) (left (right rfl))) (atVar v78) (left (left (right rfl)))) (atVar v80) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (right (right (right (right (left (left rfl))))))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left (left (left (left (left rfl)))))))))) (right (right (left (right (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v80) (left (right rfl))) (atVar s) (right (left (left rfl)))) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left (left (left rfl)))))) (cat (cat (atVar p) (cat (cat (cat (atVar v82) (atVar v84) (left (right rfl))) (atVar v86) (left (left (right rfl)))) (atVar v88) (left (left (left (right rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (left (right (right rfl))))))) (left (right (right (right (left (left (left (left (right (right (right rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
            rw [e7,e55]
            exact ⟨⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨p13, ⟨hs2, ⟨hs5, ⟨p14, ⟨p15, ⟨p16, ⟨p17, ⟨(Or.inr p19), ⟨(Or.inr p21), ⟨(Or.inr p23), ⟨(Or.inr p25), ⟨(Or.inl p26), (Or.inl p27)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
                (extBox (Nat.le_antisymm p56 p57) (Nat.le_antisymm p58 p59) (Nat.le_antisymm p60 p61) (Nat.le_antisymm p62 p63) (Nat.le_antisymm p64 p65) (Nat.le_antisymm p66 p67) (Nat.le_antisymm p68 p69) (Nat.le_antisymm p70 p71) (Nat.le_antisymm p72 p73)),
                rfl,
                (Nat.le_antisymm p90 p91)⟩
          · intro hs5
            let y6 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(r + 3),(q + 2),(p + 1),(s + 4),(h + 4)⟩
            have e7 : links l = y6 := by
              unfold links
              exact (ifL hs1 (ifL hs2 (ifR (noLe hs3) (ifR (noLe hs4) (ifR (noLe hs5) rfl)))))
            have p8 : 1 ≤ (x + 1) :=
              (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
            have p9 : ((x + 1) + 1) ≤ (y + 2) :=
              (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p10 : ((y + 2) + 1) ≤ (z + 3) :=
              (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p11 : ((z + 3) + 1) ≤ (v + 4) :=
              (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs5) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.1 hs2))) 2 (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar q) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar r) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 3) (left (left (left (left (left rfl)))))))))
            have p12 : ((x + 1) + 1) ≤ (r + 3) :=
              (show ((x + 1) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1)) (Nat.add_le_add hs2 (Nat.add_le_add hyp.2.1 hyp.1))) 4 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atVar x) (right (left rfl))) (right (right (left rfl)))) (left (left (left (right (right (right rfl))))))) (cat (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar z) (atVar y) (right (left rfl))) (left (right (right rfl)))) (right (left (left (left (right (right rfl))))))) (atConst 5) (left (left (left (left (left (left rfl))))))))))
            have p13 : ((y + 2) + 1) ≤ (q + 2) :=
              (show ((y + 2) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs2 hyp.2.1)) 2 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar y) (right (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (left (left (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p14 : ((v + 4) + 1) ≤ (s + 4) :=
              (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p15 : (r + 3) ≤ (h + 4) :=
              (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p16 : (q + 2) ≤ (h + 4) :=
              (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs4)) 1 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
            have p17 : (p + 1) ≤ (h + 4) :=
              (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs3)) 1 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
            have p18 : (s + 4) ≤ (h + 4) :=
              (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p19 : ((y + 2) + 1) ≤ (r + 3) :=
              (show ((y + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add hs2 hyp.2.1))) 3 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar y) (right (left rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
            have p20 : ((q + 2) + 1) ≤ (r + 3) :=
              (show ((q + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.1 bad0) 0 (cat (atVar q) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p21 : ((z + 3) + 1) ≤ (r + 3) :=
              (show ((z + 3) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 hs2)) 2 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p22 : ((p + 1) + 1) ≤ (r + 3) :=
              (show ((p + 1) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.1 bad0)) 1 (cat (atVar q) (cat (atVar p) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar r) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p23 : (r + 3) ≤ (v + 4) :=
              (show (r + 3) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs5 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p24 : ((z + 3) + 1) ≤ (q + 2) :=
              (show ((z + 3) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.1 hs2)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p25 : ((p + 1) + 1) ≤ (q + 2) :=
              (show ((p + 1) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.1 bad0) 0 (cat (atVar p) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p26 : (q + 2) ≤ (v + 4) :=
              (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs5 (Nat.add_le_add hyp.2.2.2.2.1 bad0)) 1 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p27 : (p + 1) ≤ (v + 4) :=
              (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs5 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 bad0)) 2 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            let v28 := ((x + 1) - 1)
            have h29 : ((1 + v28) = (x + 1)) := rejoin p8
            have p30 : 2 ≤ (y + 2) :=
              (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
            let v31 := ((y + 2) - 2)
            have h32 : ((2 + v31) = (y + 2)) := rejoin p30
            have p33 : 3 ≤ (z + 3) :=
              (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
            let v34 := ((z + 3) - 3)
            have h35 : ((3 + v34) = (z + 3)) := rejoin p33
            have p36 : 4 ≤ (v + 4) :=
              (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.add_le_add hs5 hyp.2.2.2.2.1)) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add hs2 (Nat.zero_le z)))) 2 (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (atVar p) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (left (left (right rfl)))))) (cat (cat (cat (atConst 4) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (right (right rfl))) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (atConst 3) (left (left (left (left (left rfl)))))))))
            let v37 := ((v + 4) - 4)
            have h38 : ((4 + v37) = (v + 4)) := rejoin p36
            have p39 : 1 ≤ (p + 1) :=
              (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs2 (Nat.zero_le z))) 3 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 4) (left (left rfl))))))
            let v40 := ((p + 1) - 1)
            have h41 : ((1 + v40) = (p + 1)) := rejoin p39
            have p42 : 2 ≤ (q + 2) :=
              (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs2 (Nat.zero_le z))) 3 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (right rfl)))) (cat (cat (cat (atConst 2) (atVar q) (right rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (left (right rfl)))) (atConst 4) (left (left (left rfl)))))))
            let v43 := ((q + 2) - 2)
            have h44 : ((2 + v43) = (q + 2)) := rejoin p42
            have p45 : 3 ≤ (r + 3) :=
              (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add hs2 (Nat.zero_le z)))) 3 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 3) (atVar r) (right rfl)) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
            let v46 := ((r + 3) - 3)
            have h47 : ((3 + v46) = (r + 3)) := rejoin p45
            have p48 : 4 ≤ (s + 4) :=
              (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le s)) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar s) (right rfl)) (atConst 1) (left rfl)))))
            let v49 := ((s + 4) - 4)
            have h50 : ((4 + v49) = (s + 4)) := rejoin p48
            have p51 : 4 ≤ (h + 4) :=
              (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
            let v52 := ((h + 4) - 4)
            have h53 : ((4 + v52) = (h + 4)) := rejoin p51
            let y54 : Box := ⟨v28,v31,v34,v37,v40,v43,v46,v49,v52⟩
            have e55 : coords y6 = y54 := by
              unfold coords
              exact (ifL p19 (ifL p24 (ifR (noLe hs3) (ifR (noLe hs4) (ifR (noLe hs5) rfl)))))
            have p56 : v28 ≤ x :=
              (show v28 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h29) bad0) 0 (cat (cat (atConst 1) (atVar v28) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v28) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p57 : x ≤ v28 :=
              (show x ≤ v28 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h29)) 0 (cat (cat (atVar v28) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v28) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p58 : v31 ≤ y :=
              (show v31 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h32) bad0) 0 (cat (cat (atConst 2) (atVar v31) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v31) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p59 : y ≤ v31 :=
              (show y ≤ v31 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h32)) 0 (cat (cat (atVar v31) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v31) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p60 : v34 ≤ z :=
              (show v34 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h35) bad0) 0 (cat (cat (atConst 3) (atVar v34) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v34) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p61 : z ≤ v34 :=
              (show z ≤ v34 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h35)) 0 (cat (cat (atVar v34) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v34) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p62 : v37 ≤ v :=
              (show v37 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h38) bad0) 0 (cat (cat (atConst 4) (atVar v37) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v37) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p63 : v ≤ v37 :=
              (show v ≤ v37 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h38)) 0 (cat (cat (atVar v37) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v37) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p64 : v40 ≤ p :=
              (show v40 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h41) bad0) 0 (cat (cat (atConst 1) (atVar v40) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v40) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p65 : p ≤ v40 :=
              (show p ≤ v40 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h41)) 0 (cat (cat (atVar v40) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v40) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p66 : v43 ≤ q :=
              (show v43 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h44) bad0) 0 (cat (cat (atConst 2) (atVar v43) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v43) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p67 : q ≤ v43 :=
              (show q ≤ v43 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h44)) 0 (cat (cat (atVar v43) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v43) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p68 : v46 ≤ r :=
              (show v46 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h47) bad0) 0 (cat (cat (atConst 3) (atVar v46) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v46) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p69 : r ≤ v46 :=
              (show r ≤ v46 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h47)) 0 (cat (cat (atVar v46) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v46) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p70 : v49 ≤ s :=
              (show v49 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h50) bad0) 0 (cat (cat (atConst 4) (atVar v49) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v49) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p71 : s ≤ v49 :=
              (show s ≤ v49 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h50)) 0 (cat (cat (atVar v49) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v49) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p72 : v52 ≤ h :=
              (show v52 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h53) bad0) 0 (cat (cat (atConst 4) (atVar v52) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v52) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p73 : h ≤ v52 :=
              (show h ≤ v52 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h53)) 0 (cat (cat (atVar v52) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v52) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            let v74 := ((r + 3) - ((x + 1) + 1))
            have h75 : ((((x + 1) + 1) + v74) = (r + 3)) := rejoin p12
            let v76 := ((q + 2) - ((y + 2) + 1))
            have h77 : ((((y + 2) + 1) + v76) = (q + 2)) := rejoin p13
            let v78 := ((p + 1) - ((z + 3) + 1))
            have h79 : ((((z + 3) + 1) + v78) = (p + 1)) := rejoin hs2
            let v80 := ((s + 4) - ((v + 4) + 1))
            have h81 : ((((v + 4) + 1) + v80) = (s + 4)) := rejoin p14
            let v82 := (p - (x + 1))
            have h83 : (((x + 1) + v82) = p) := rejoin hyp.2.2.2.2.2.2.2.1
            let v84 := (q - (y + 1))
            have h85 : (((y + 1) + v84) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
            let v86 := (r - (z + 1))
            have h87 : (((z + 1) + v86) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
            let v88 := (s - (v + 1))
            have h89 : (((v + 1) + v88) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
            have p90 : (((v74 + v76) + v78) + v80) ≤ (((v82 + v84) + v86) + v88) :=
              (show (((v74 + v76) + v78) + v80) ≤ (((v82 + v84) + v86) + v88) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h85) (eqR h87)) (Nat.add_le_add (eqR h89) (eqL h81))) (Nat.add_le_add (Nat.add_le_add (eqL h79) (eqL h77)) (Nat.add_le_add (eqL h75) (Nat.add_le_add bad0 (eqR h83))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v80) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v82) (atVar v84) (left (right rfl))) (atVar v86) (left (left (right rfl)))) (atVar v88) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v86) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v88) (left (right rfl))) (cat (atVar s) (atConst 4) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (cat (cat (cat (atVar v74) (atVar v76) (left (right rfl))) (atVar v78) (left (left (right rfl)))) (atVar v80) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (left (left (right (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
            have p91 : (((v82 + v84) + v86) + v88) ≤ (((v74 + v76) + v78) + v80) :=
              (show (((v82 + v84) + v86) + v88) ≤ (((v74 + v76) + v78) + v80) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h81) (eqL h89)) (Nat.add_le_add (eqL h87) (eqL h85))) (Nat.add_le_add (Nat.add_le_add (eqL h83) bad0) (Nat.add_le_add (eqR h75) (Nat.add_le_add (eqR h77) (eqR h79))))) 0 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v88) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v86) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (right (left (right (left rfl))))) (left (left (right (right (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (cat (cat (atVar v74) (atVar v76) (left (right rfl))) (atVar v78) (left (left (right rfl)))) (atVar v80) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (right (right (right (right (left (left rfl))))))) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left (left (left (left (left rfl)))))))))) (right (right (right (left (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v80) (left (right rfl))) (atVar s) (right (left (left rfl)))) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left (left (left rfl)))))) (cat (cat (atVar p) (cat (cat (cat (atVar v82) (atVar v84) (left (right rfl))) (atVar v86) (left (left (right rfl)))) (atVar v88) (left (left (left (right rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (left (right (left (right rfl))))) (left (right (right (left (right (right rfl))))))) (left (right (right (right (left (left (left (left (right (right (right rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
            rw [e7,e55]
            exact ⟨⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨p13, ⟨hs2, ⟨p14, ⟨p15, ⟨p16, ⟨p17, ⟨p18, ⟨(Or.inr p20), ⟨(Or.inr p22), ⟨(Or.inl p23), ⟨(Or.inr p25), ⟨(Or.inl p26), (Or.inl p27)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
                (extBox (Nat.le_antisymm p56 p57) (Nat.le_antisymm p58 p59) (Nat.le_antisymm p60 p61) (Nat.le_antisymm p62 p63) (Nat.le_antisymm p64 p65) (Nat.le_antisymm p66 p67) (Nat.le_antisymm p68 p69) (Nat.le_antisymm p70 p71) (Nat.le_antisymm p72 p73)),
                rfl,
                (Nat.le_antisymm p90 p91)⟩
    · intro hs2
      refine altLe ((z + 3) + 1) (q + 2) ?_ ?_
      · intro hs3
        refine altLe ((v + 4) + 1) (q + 2) ?_ ?_
        · intro hs4
          let y5 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(s + 4),(p + 1),(r + 3),(q + 2),(h + 4)⟩
          have e6 : links l = y5 := by
            unfold links
            exact (ifL hs1 (ifR (noLe hs2) (ifL hs3 (ifL hs4 rfl))))
          have p7 : 1 ≤ (x + 1) :=
            (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
          have p8 : ((x + 1) + 1) ≤ (y + 2) :=
            (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p9 : ((y + 2) + 1) ≤ (z + 3) :=
            (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p10 : ((z + 3) + 1) ≤ (v + 4) :=
            (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p11 : ((x + 1) + 1) ≤ (s + 4) :=
            (show ((x + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) (Nat.add_le_add (Nat.add_le_add hs4 hyp.2.2.1) (Nat.add_le_add hs2 hyp.2.2.2.2.2.2.2.1))) 4 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right (left rfl))))) (right (left (left (left (right (right (right rfl)))))))) (cat (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (right (left (left (right rfl))))) (right (right (left (left (right (left (right rfl)))))))) (atConst 5) (left (left (left (left (left (left (left rfl)))))))))))
          have p12 : ((z + 3) + 1) ≤ (r + 3) :=
            (show ((z + 3) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p13 : (s + 4) ≤ (h + 4) :=
            (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p14 : (p + 1) ≤ (h + 4) :=
            (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hs4)) (Nat.add_le_add (Nat.add_le_add hyp.2.2.1 hs2) (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1))) 4 (cat (cat (atVar r) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (right (left rfl))))) (right (right (left (left (right (left (right rfl)))))))) (cat (cat (cat (atVar s) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (cat (cat (atVar v) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (right (right (left (left rfl))))) (right (right (left (left (left (right (right rfl)))))))) (atConst 5) (left (left (left (left (left (left (left rfl)))))))))))
          have p15 : (r + 3) ≤ (h + 4) :=
            (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p16 : (q + 2) ≤ (h + 4) :=
            (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1) (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 2 (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atVar s) (atVar r) (right (left rfl))) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p17 : ((y + 2) + 1) ≤ (s + 4) :=
            (show ((y + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.1 hs1))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
          have p18 : ((p + 1) + 1) ≤ (s + 4) :=
            (show ((p + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hs4)) (Nat.add_le_add hyp.2.2.1 (Nat.add_le_add hs2 bad0))) 3 (cat (cat (atVar r) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (atVar z) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (right (left rfl)))) (right (left (left (right (left (right rfl))))))) (cat (cat (cat (atVar s) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (cat (atVar v) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right rfl)))) (right (left (left (left (right (right rfl))))))) (atConst 4) (left (left (left (left (left (left rfl))))))))))
          have p19 : ((z + 3) + 1) ≤ (s + 4) :=
            (show ((z + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hs4 hyp.2.2.1))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
          have p20 : ((r + 3) + 1) ≤ (s + 4) :=
            (show ((r + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p21 : ((v + 4) + 1) ≤ (s + 4) :=
            (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 hs4)) 2 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p22 : ((q + 2) + 1) ≤ (s + 4) :=
            (show ((q + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 bad0)) 1 (cat (atVar r) (cat (atVar q) (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar s) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p23 : (p + 1) ≤ (z + 3) :=
            (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p24 : (p + 1) ≤ (v + 4) :=
            (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 hyp.2.2.1)) 1 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v) (left (right rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p25 : ((v + 4) + 1) ≤ (r + 3) :=
            (show ((v + 4) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs4 (Nat.add_le_add bad0 hyp.2.2.2.2.1)) 1 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p26 : ((q + 2) + 1) ≤ (r + 3) :=
            (show ((q + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar r) (left (right rfl))) (atConst 1) (left (left rfl))))))
          let v27 := ((x + 1) - 1)
          have h28 : ((1 + v27) = (x + 1)) := rejoin p7
          have p29 : 2 ≤ (y + 2) :=
            (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
          let v30 := ((y + 2) - 2)
          have h31 : ((2 + v30) = (y + 2)) := rejoin p29
          have p32 : 3 ≤ (z + 3) :=
            (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
          let v33 := ((z + 3) - 3)
          have h34 : ((3 + v33) = (z + 3)) := rejoin p32
          have p35 : 4 ≤ (v + 4) :=
            (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
          let v36 := ((v + 4) - 4)
          have h37 : ((4 + v36) = (v + 4)) := rejoin p35
          have p38 : 1 ≤ (p + 1) :=
            (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs1 (Nat.zero_le y))) 2 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
          let v39 := ((p + 1) - 1)
          have h40 : ((1 + v39) = (p + 1)) := rejoin p38
          have p41 : 2 ≤ (q + 2) :=
            (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs4 (Nat.zero_le v))) 3 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 2) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (right rfl))) (atConst 4) (left (left rfl))))))
          let v42 := ((q + 2) - 2)
          have h43 : ((2 + v42) = (q + 2)) := rejoin p41
          have p44 : 3 ≤ (r + 3) :=
            (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le r)) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar r) (right rfl)) (atConst 1) (left rfl)))))
          let v45 := ((r + 3) - 3)
          have h46 : ((3 + v45) = (r + 3)) := rejoin p44
          have p47 : 4 ≤ (s + 4) :=
            (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hs4 (Nat.zero_le v)))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 4) (atVar s) (right rfl)) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
          let v48 := ((s + 4) - 4)
          have h49 : ((4 + v48) = (s + 4)) := rejoin p47
          have p50 : 4 ≤ (h + 4) :=
            (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
          let v51 := ((h + 4) - 4)
          have h52 : ((4 + v51) = (h + 4)) := rejoin p50
          let y53 : Box := ⟨v27,v30,v33,v36,v39,v42,v45,v48,v51⟩
          have e54 : coords y5 = y53 := by
            unfold coords
            exact (ifL p17 (ifR (noLe hs2) (ifL p19 (ifL p25 rfl))))
          have p55 : v27 ≤ x :=
            (show v27 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h28) bad0) 0 (cat (cat (atConst 1) (atVar v27) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v27) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p56 : x ≤ v27 :=
            (show x ≤ v27 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h28)) 0 (cat (cat (atVar v27) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v27) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p57 : v30 ≤ y :=
            (show v30 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h31) bad0) 0 (cat (cat (atConst 2) (atVar v30) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v30) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p58 : y ≤ v30 :=
            (show y ≤ v30 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h31)) 0 (cat (cat (atVar v30) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v30) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p59 : v33 ≤ z :=
            (show v33 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h34) bad0) 0 (cat (cat (atConst 3) (atVar v33) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v33) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p60 : z ≤ v33 :=
            (show z ≤ v33 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h34)) 0 (cat (cat (atVar v33) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v33) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p61 : v36 ≤ v :=
            (show v36 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h37) bad0) 0 (cat (cat (atConst 4) (atVar v36) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v36) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p62 : v ≤ v36 :=
            (show v ≤ v36 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h37)) 0 (cat (cat (atVar v36) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v36) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p63 : v39 ≤ p :=
            (show v39 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h40) bad0) 0 (cat (cat (atConst 1) (atVar v39) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v39) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p64 : p ≤ v39 :=
            (show p ≤ v39 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h40)) 0 (cat (cat (atVar v39) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v39) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p65 : v42 ≤ q :=
            (show v42 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h43) bad0) 0 (cat (cat (atConst 2) (atVar v42) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v42) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p66 : q ≤ v42 :=
            (show q ≤ v42 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h43)) 0 (cat (cat (atVar v42) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v42) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p67 : v45 ≤ r :=
            (show v45 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h46) bad0) 0 (cat (cat (atConst 3) (atVar v45) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v45) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p68 : r ≤ v45 :=
            (show r ≤ v45 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h46)) 0 (cat (cat (atVar v45) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v45) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p69 : v48 ≤ s :=
            (show v48 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h49) bad0) 0 (cat (cat (atConst 4) (atVar v48) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v48) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p70 : s ≤ v48 :=
            (show s ≤ v48 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h49)) 0 (cat (cat (atVar v48) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v48) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p71 : v51 ≤ h :=
            (show v51 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h52) bad0) 0 (cat (cat (atConst 4) (atVar v51) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v51) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p72 : h ≤ v51 :=
            (show h ≤ v51 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h52)) 0 (cat (cat (atVar v51) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v51) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          let v73 := ((s + 4) - ((x + 1) + 1))
          have h74 : ((((x + 1) + 1) + v73) = (s + 4)) := rejoin p11
          let v75 := ((p + 1) - ((y + 2) + 1))
          have h76 : ((((y + 2) + 1) + v75) = (p + 1)) := rejoin hs1
          let v77 := ((r + 3) - ((z + 3) + 1))
          have h78 : ((((z + 3) + 1) + v77) = (r + 3)) := rejoin p12
          let v79 := ((q + 2) - ((v + 4) + 1))
          have h80 : ((((v + 4) + 1) + v79) = (q + 2)) := rejoin hs4
          let v81 := (p - (x + 1))
          have h82 : (((x + 1) + v81) = p) := rejoin hyp.2.2.2.2.2.2.2.1
          let v83 := (q - (y + 1))
          have h84 : (((y + 1) + v83) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
          let v85 := (r - (z + 1))
          have h86 : (((z + 1) + v85) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
          let v87 := (s - (v + 1))
          have h88 : (((v + 1) + v87) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
          have p89 : (((v73 + v75) + v77) + v79) ≤ (((v81 + v83) + v85) + v87) :=
            (show (((v73 + v75) + v77) + v79) ≤ (((v81 + v83) + v85) + v87) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h84) (eqR h86)) (Nat.add_le_add (eqR h88) (eqL h80))) (Nat.add_le_add (Nat.add_le_add (eqL h78) (eqL h76)) (Nat.add_le_add (eqL h74) (Nat.add_le_add bad0 (eqR h82))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v79) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v81) (atVar v83) (left (right rfl))) (atVar v85) (left (left (right rfl)))) (atVar v87) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v85) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v87) (left (right rfl))) (cat (atVar q) (atConst 2) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (cat (cat (atVar v73) (atVar v75) (left (right rfl))) (atVar v77) (left (left (right rfl)))) (atVar v79) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (left (left (right (right (right (right (right (right (right rfl)))))))))) (right (left (right (right (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          have p90 : (((v81 + v83) + v85) + v87) ≤ (((v73 + v75) + v77) + v79) :=
            (show (((v81 + v83) + v85) + v87) ≤ (((v73 + v75) + v77) + v79) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h80) (eqR h78)) (Nat.add_le_add (eqL h88) (eqL h86))) (Nat.add_le_add (Nat.add_le_add (eqL h84) (eqL h82)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h74) (eqR h76))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v87) (left (right rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v85) (right (left rfl))) (left (right (left (right rfl))))) (left (left (right (right (right (right rfl))))))) (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (cat (atVar v73) (atVar v75) (left (right rfl))) (atVar v77) (left (left (right rfl)))) (atVar v79) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (right (right (right (right (right (right (left (left (left (left rfl))))))))))) (right (left (left (right (left (right (right (right (right (right (right (left (left (right (right (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v79) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (right (left rfl))) (left (right (left (right rfl))))) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (cat (cat (atVar q) (atVar p) (right (left rfl))) (cat (cat (cat (cat (atVar v81) (atVar v83) (left (right rfl))) (atVar v85) (left (left (right rfl)))) (atVar v87) (left (left (left (right rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (left (right (left (right rfl))))) (right (right (left (left (left (left (right (right rfl))))))))) (left (left (right (right (right (right (right (right (right (right rfl))))))))))) (right (right (left (left (left (right (right (left (left (right (right (right (right (right (right (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          rw [e6,e54]
          exact ⟨⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨hs1, ⟨p12, ⟨hs4, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨(Or.inr p18), ⟨(Or.inr p20), ⟨(Or.inr p22), ⟨(Or.inl p23), ⟨(Or.inl p24), (Or.inr p26)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
              (extBox (Nat.le_antisymm p55 p56) (Nat.le_antisymm p57 p58) (Nat.le_antisymm p59 p60) (Nat.le_antisymm p61 p62) (Nat.le_antisymm p63 p64) (Nat.le_antisymm p65 p66) (Nat.le_antisymm p67 p68) (Nat.le_antisymm p69 p70) (Nat.le_antisymm p71 p72)),
              rfl,
              (Nat.le_antisymm p89 p90)⟩
        · intro hs4
          refine altLe ((v + 4) + 1) (r + 3) ?_ ?_
          · intro hs5
            let y6 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(s + 4),(p + 1),(q + 2),(r + 3),(h + 4)⟩
            have e7 : links l = y6 := by
              unfold links
              exact (ifL hs1 (ifR (noLe hs2) (ifL hs3 (ifR (noLe hs4) (ifL hs5 rfl)))))
            have p8 : 1 ≤ (x + 1) :=
              (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
            have p9 : ((x + 1) + 1) ≤ (y + 2) :=
              (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p10 : ((y + 2) + 1) ≤ (z + 3) :=
              (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p11 : ((z + 3) + 1) ≤ (v + 4) :=
              (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p12 : ((x + 1) + 1) ≤ (s + 4) :=
              (show ((x + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.1 hyp.2.2.2.2.2.2.2.1))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (cat (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
            have p13 : (s + 4) ≤ (h + 4) :=
              (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p14 : (p + 1) ≤ (h + 4) :=
              (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1))) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
            have p15 : (q + 2) ≤ (h + 4) :=
              (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p16 : (r + 3) ≤ (h + 4) :=
              (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p17 : ((y + 2) + 1) ≤ (s + 4) :=
              (show ((y + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p18 : ((p + 1) + 1) ≤ (s + 4) :=
              (show ((p + 1) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1)) 2 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left (left rfl))))) (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p19 : ((z + 3) + 1) ≤ (s + 4) :=
              (show ((z + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p20 : ((q + 2) + 1) ≤ (s + 4) :=
              (show ((q + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 1 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p21 : ((v + 4) + 1) ≤ (s + 4) :=
              (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p22 : ((r + 3) + 1) ≤ (s + 4) :=
              (show ((r + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p23 : (p + 1) ≤ (z + 3) :=
              (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p24 : (p + 1) ≤ (v + 4) :=
              (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs4 hyp.2.2.2.1)) 1 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p25 : (q + 2) ≤ (v + 4) :=
              (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs4) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            let v26 := ((x + 1) - 1)
            have h27 : ((1 + v26) = (x + 1)) := rejoin p8
            have p28 : 2 ≤ (y + 2) :=
              (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
            let v29 := ((y + 2) - 2)
            have h30 : ((2 + v29) = (y + 2)) := rejoin p28
            have p31 : 3 ≤ (z + 3) :=
              (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
            let v32 := ((z + 3) - 3)
            have h33 : ((3 + v32) = (z + 3)) := rejoin p31
            have p34 : 4 ≤ (v + 4) :=
              (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
            let v35 := ((v + 4) - 4)
            have h36 : ((4 + v35) = (v + 4)) := rejoin p34
            have p37 : 1 ≤ (p + 1) :=
              (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs1 (Nat.zero_le y))) 2 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
            let v38 := ((p + 1) - 1)
            have h39 : ((1 + v38) = (p + 1)) := rejoin p37
            have p40 : 2 ≤ (q + 2) :=
              (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (Nat.zero_le z))) 2 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 2) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
            let v41 := ((q + 2) - 2)
            have h42 : ((2 + v41) = (q + 2)) := rejoin p40
            have p43 : 3 ≤ (r + 3) :=
              (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs5 (Nat.zero_le v))) 2 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 3) (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
            let v44 := ((r + 3) - 3)
            have h45 : ((3 + v44) = (r + 3)) := rejoin p43
            have p46 : 4 ≤ (s + 4) :=
              (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le s)) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar s) (right rfl)) (atConst 1) (left rfl)))))
            let v47 := ((s + 4) - 4)
            have h48 : ((4 + v47) = (s + 4)) := rejoin p46
            have p49 : 4 ≤ (h + 4) :=
              (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
            let v50 := ((h + 4) - 4)
            have h51 : ((4 + v50) = (h + 4)) := rejoin p49
            let y52 : Box := ⟨v26,v29,v32,v35,v38,v41,v44,v47,v50⟩
            have e53 : coords y6 = y52 := by
              unfold coords
              exact (ifL p17 (ifR (noLe hs2) (ifL p19 (ifR (noLe hs4) (ifL p21 rfl)))))
            have p54 : v26 ≤ x :=
              (show v26 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h27) bad0) 0 (cat (cat (atConst 1) (atVar v26) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v26) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p55 : x ≤ v26 :=
              (show x ≤ v26 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h27)) 0 (cat (cat (atVar v26) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v26) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p56 : v29 ≤ y :=
              (show v29 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h30) bad0) 0 (cat (cat (atConst 2) (atVar v29) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v29) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p57 : y ≤ v29 :=
              (show y ≤ v29 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h30)) 0 (cat (cat (atVar v29) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v29) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p58 : v32 ≤ z :=
              (show v32 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h33) bad0) 0 (cat (cat (atConst 3) (atVar v32) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v32) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p59 : z ≤ v32 :=
              (show z ≤ v32 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h33)) 0 (cat (cat (atVar v32) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v32) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p60 : v35 ≤ v :=
              (show v35 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h36) bad0) 0 (cat (cat (atConst 4) (atVar v35) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v35) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p61 : v ≤ v35 :=
              (show v ≤ v35 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h36)) 0 (cat (cat (atVar v35) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v35) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p62 : v38 ≤ p :=
              (show v38 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h39) bad0) 0 (cat (cat (atConst 1) (atVar v38) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v38) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p63 : p ≤ v38 :=
              (show p ≤ v38 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h39)) 0 (cat (cat (atVar v38) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v38) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p64 : v41 ≤ q :=
              (show v41 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h42) bad0) 0 (cat (cat (atConst 2) (atVar v41) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v41) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p65 : q ≤ v41 :=
              (show q ≤ v41 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h42)) 0 (cat (cat (atVar v41) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v41) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p66 : v44 ≤ r :=
              (show v44 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h45) bad0) 0 (cat (cat (atConst 3) (atVar v44) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v44) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p67 : r ≤ v44 :=
              (show r ≤ v44 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h45)) 0 (cat (cat (atVar v44) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v44) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p68 : v47 ≤ s :=
              (show v47 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h48) bad0) 0 (cat (cat (atConst 4) (atVar v47) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v47) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p69 : s ≤ v47 :=
              (show s ≤ v47 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h48)) 0 (cat (cat (atVar v47) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v47) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p70 : v50 ≤ h :=
              (show v50 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h51) bad0) 0 (cat (cat (atConst 4) (atVar v50) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v50) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p71 : h ≤ v50 :=
              (show h ≤ v50 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h51)) 0 (cat (cat (atVar v50) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v50) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            let v72 := ((s + 4) - ((x + 1) + 1))
            have h73 : ((((x + 1) + 1) + v72) = (s + 4)) := rejoin p12
            let v74 := ((p + 1) - ((y + 2) + 1))
            have h75 : ((((y + 2) + 1) + v74) = (p + 1)) := rejoin hs1
            let v76 := ((q + 2) - ((z + 3) + 1))
            have h77 : ((((z + 3) + 1) + v76) = (q + 2)) := rejoin hs3
            let v78 := ((r + 3) - ((v + 4) + 1))
            have h79 : ((((v + 4) + 1) + v78) = (r + 3)) := rejoin hs5
            let v80 := (p - (x + 1))
            have h81 : (((x + 1) + v80) = p) := rejoin hyp.2.2.2.2.2.2.2.1
            let v82 := (q - (y + 1))
            have h83 : (((y + 1) + v82) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
            let v84 := (r - (z + 1))
            have h85 : (((z + 1) + v84) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
            let v86 := (s - (v + 1))
            have h87 : (((v + 1) + v86) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
            have p88 : (((v72 + v74) + v76) + v78) ≤ (((v80 + v82) + v84) + v86) :=
              (show (((v72 + v74) + v76) + v78) ≤ (((v80 + v82) + v84) + v86) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h83) (eqR h85)) (Nat.add_le_add (eqR h87) (eqL h79))) (Nat.add_le_add (Nat.add_le_add (eqL h77) (eqL h75)) (Nat.add_le_add (eqL h73) (Nat.add_le_add bad0 (eqR h81))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v80) (atVar v82) (left (right rfl))) (atVar v84) (left (left (right rfl)))) (atVar v86) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v86) (left (right rfl))) (cat (atVar r) (atConst 3) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (cat (cat (atVar v72) (atVar v74) (left (right rfl))) (atVar v76) (left (left (right rfl)))) (atVar v78) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (left (left (right (right (right (right (right (right (right rfl)))))))))) (right (right (left (right (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
            have p89 : (((v80 + v82) + v84) + v86) ≤ (((v72 + v74) + v76) + v78) :=
              (show (((v80 + v82) + v84) + v86) ≤ (((v72 + v74) + v76) + v78) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h77) (eqR h79)) (Nat.add_le_add (eqL h87) (eqL h85))) (Nat.add_le_add (Nat.add_le_add (eqL h83) (eqL h81)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h73) (eqR h75))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v86) (left (right rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (left (right (left (right rfl))))) (left (left (right (right (right (right rfl))))))) (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (cat (atVar v72) (atVar v74) (left (right rfl))) (atVar v76) (left (left (right rfl)))) (atVar v78) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (right (right (right (right (right (right (left (left (left (left rfl))))))))))) (right (left (left (right (left (right (right (right (right (right (right (left (left (right (right (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (left (right rfl))) (right (left (right (left rfl))))) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (cat (cat (atVar q) (atVar p) (right (left rfl))) (cat (cat (cat (cat (atVar v80) (atVar v82) (left (right rfl))) (atVar v84) (left (left (right rfl)))) (atVar v86) (left (left (left (right rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (left (right (left (right rfl))))) (right (right (left (left (left (left (right (right rfl))))))))) (left (left (right (right (right (right (right (right (right (right rfl))))))))))) (right (right (left (left (left (right (right (left (left (right (right (right (right (right (right (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
            rw [e7,e53]
            exact ⟨⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨hs1, ⟨hs3, ⟨hs5, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨(Or.inr p18), ⟨(Or.inr p20), ⟨(Or.inr p22), ⟨(Or.inl p23), ⟨(Or.inl p24), (Or.inl p25)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
                (extBox (Nat.le_antisymm p54 p55) (Nat.le_antisymm p56 p57) (Nat.le_antisymm p58 p59) (Nat.le_antisymm p60 p61) (Nat.le_antisymm p62 p63) (Nat.le_antisymm p64 p65) (Nat.le_antisymm p66 p67) (Nat.le_antisymm p68 p69) (Nat.le_antisymm p70 p71)),
                rfl,
                (Nat.le_antisymm p88 p89)⟩
          · intro hs5
            let y6 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(r + 3),(p + 1),(q + 2),(s + 4),(h + 4)⟩
            have e7 : links l = y6 := by
              unfold links
              exact (ifL hs1 (ifR (noLe hs2) (ifL hs3 (ifR (noLe hs4) (ifR (noLe hs5) rfl)))))
            have p8 : 1 ≤ (x + 1) :=
              (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
            have p9 : ((x + 1) + 1) ≤ (y + 2) :=
              (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p10 : ((y + 2) + 1) ≤ (z + 3) :=
              (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p11 : ((z + 3) + 1) ≤ (v + 4) :=
              (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p12 : ((x + 1) + 1) ≤ (r + 3) :=
              (show ((x + 1) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 hyp.2.2.2.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p13 : ((v + 4) + 1) ≤ (s + 4) :=
              (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p14 : (r + 3) ≤ (h + 4) :=
              (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p15 : (p + 1) ≤ (h + 4) :=
              (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1))) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
            have p16 : (q + 2) ≤ (h + 4) :=
              (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs4)) 1 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
            have p17 : (s + 4) ≤ (h + 4) :=
              (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p18 : ((y + 2) + 1) ≤ (r + 3) :=
              (show ((y + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p19 : ((p + 1) + 1) ≤ (r + 3) :=
              (show ((p + 1) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1)) 1 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
            have p20 : ((z + 3) + 1) ≤ (r + 3) :=
              (show ((z + 3) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p21 : ((q + 2) + 1) ≤ (r + 3) :=
              (show ((q + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar r) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p22 : (r + 3) ≤ (v + 4) :=
              (show (r + 3) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs5 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p23 : (p + 1) ≤ (z + 3) :=
              (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p24 : (p + 1) ≤ (v + 4) :=
              (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs5) (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1)) 2 (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left (left rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
            have p25 : (q + 2) ≤ (v + 4) :=
              (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs5 hyp.2.2.2.2.1)) 1 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
            let v26 := ((x + 1) - 1)
            have h27 : ((1 + v26) = (x + 1)) := rejoin p8
            have p28 : 2 ≤ (y + 2) :=
              (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
            let v29 := ((y + 2) - 2)
            have h30 : ((2 + v29) = (y + 2)) := rejoin p28
            have p31 : 3 ≤ (z + 3) :=
              (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
            let v32 := ((z + 3) - 3)
            have h33 : ((3 + v32) = (z + 3)) := rejoin p31
            have p34 : 4 ≤ (v + 4) :=
              (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
            let v35 := ((v + 4) - 4)
            have h36 : ((4 + v35) = (v + 4)) := rejoin p34
            have p37 : 1 ≤ (p + 1) :=
              (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs1 (Nat.zero_le y))) 2 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
            let v38 := ((p + 1) - 1)
            have h39 : ((1 + v38) = (p + 1)) := rejoin p37
            have p40 : 2 ≤ (q + 2) :=
              (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (Nat.zero_le z))) 2 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 2) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
            let v41 := ((q + 2) - 2)
            have h42 : ((2 + v41) = (q + 2)) := rejoin p40
            have p43 : 3 ≤ (r + 3) :=
              (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le r)) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar r) (right rfl)) (atConst 1) (left rfl)))))
            let v44 := ((r + 3) - 3)
            have h45 : ((3 + v44) = (r + 3)) := rejoin p43
            have p46 : 4 ≤ (s + 4) :=
              (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le s)) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar s) (right rfl)) (atConst 1) (left rfl)))))
            let v47 := ((s + 4) - 4)
            have h48 : ((4 + v47) = (s + 4)) := rejoin p46
            have p49 : 4 ≤ (h + 4) :=
              (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
            let v50 := ((h + 4) - 4)
            have h51 : ((4 + v50) = (h + 4)) := rejoin p49
            let y52 : Box := ⟨v26,v29,v32,v35,v38,v41,v44,v47,v50⟩
            have e53 : coords y6 = y52 := by
              unfold coords
              exact (ifL p18 (ifR (noLe hs2) (ifL p20 (ifR (noLe hs4) (ifR (noLe hs5) rfl)))))
            have p54 : v26 ≤ x :=
              (show v26 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h27) bad0) 0 (cat (cat (atConst 1) (atVar v26) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v26) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p55 : x ≤ v26 :=
              (show x ≤ v26 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h27)) 0 (cat (cat (atVar v26) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v26) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p56 : v29 ≤ y :=
              (show v29 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h30) bad0) 0 (cat (cat (atConst 2) (atVar v29) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v29) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p57 : y ≤ v29 :=
              (show y ≤ v29 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h30)) 0 (cat (cat (atVar v29) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v29) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p58 : v32 ≤ z :=
              (show v32 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h33) bad0) 0 (cat (cat (atConst 3) (atVar v32) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v32) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p59 : z ≤ v32 :=
              (show z ≤ v32 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h33)) 0 (cat (cat (atVar v32) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v32) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
            have p60 : v35 ≤ v :=
              (show v35 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h36) bad0) 0 (cat (cat (atConst 4) (atVar v35) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v35) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p61 : v ≤ v35 :=
              (show v ≤ v35 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h36)) 0 (cat (cat (atVar v35) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v35) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p62 : v38 ≤ p :=
              (show v38 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h39) bad0) 0 (cat (cat (atConst 1) (atVar v38) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v38) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p63 : p ≤ v38 :=
              (show p ≤ v38 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h39)) 0 (cat (cat (atVar v38) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v38) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p64 : v41 ≤ q :=
              (show v41 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h42) bad0) 0 (cat (cat (atConst 2) (atVar v41) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v41) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p65 : q ≤ v41 :=
              (show q ≤ v41 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h42)) 0 (cat (cat (atVar v41) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v41) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p66 : v44 ≤ r :=
              (show v44 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h45) bad0) 0 (cat (cat (atConst 3) (atVar v44) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v44) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p67 : r ≤ v44 :=
              (show r ≤ v44 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h45)) 0 (cat (cat (atVar v44) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v44) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p68 : v47 ≤ s :=
              (show v47 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h48) bad0) 0 (cat (cat (atConst 4) (atVar v47) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v47) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p69 : s ≤ v47 :=
              (show s ≤ v47 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h48)) 0 (cat (cat (atVar v47) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v47) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p70 : v50 ≤ h :=
              (show v50 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h51) bad0) 0 (cat (cat (atConst 4) (atVar v50) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v50) (left (right rfl))) (atConst 1) (left (left rfl))))))
            have p71 : h ≤ v50 :=
              (show h ≤ v50 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h51)) 0 (cat (cat (atVar v50) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v50) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
            let v72 := ((r + 3) - ((x + 1) + 1))
            have h73 : ((((x + 1) + 1) + v72) = (r + 3)) := rejoin p12
            let v74 := ((p + 1) - ((y + 2) + 1))
            have h75 : ((((y + 2) + 1) + v74) = (p + 1)) := rejoin hs1
            let v76 := ((q + 2) - ((z + 3) + 1))
            have h77 : ((((z + 3) + 1) + v76) = (q + 2)) := rejoin hs3
            let v78 := ((s + 4) - ((v + 4) + 1))
            have h79 : ((((v + 4) + 1) + v78) = (s + 4)) := rejoin p13
            let v80 := (p - (x + 1))
            have h81 : (((x + 1) + v80) = p) := rejoin hyp.2.2.2.2.2.2.2.1
            let v82 := (q - (y + 1))
            have h83 : (((y + 1) + v82) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
            let v84 := (r - (z + 1))
            have h85 : (((z + 1) + v84) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
            let v86 := (s - (v + 1))
            have h87 : (((v + 1) + v86) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
            have p88 : (((v72 + v74) + v76) + v78) ≤ (((v80 + v82) + v84) + v86) :=
              (show (((v72 + v74) + v76) + v78) ≤ (((v80 + v82) + v84) + v86) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h83) (eqR h85)) (Nat.add_le_add (eqR h87) (eqL h79))) (Nat.add_le_add (Nat.add_le_add (eqL h77) (eqL h75)) (Nat.add_le_add (eqL h73) (Nat.add_le_add bad0 (eqR h81))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v80) (atVar v82) (left (right rfl))) (atVar v84) (left (left (right rfl)))) (atVar v86) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v86) (left (right rfl))) (cat (atVar s) (atConst 4) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (cat (cat (cat (atVar v72) (atVar v74) (left (right rfl))) (atVar v76) (left (left (right rfl)))) (atVar v78) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (left (left (right (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
            have p89 : (((v80 + v82) + v84) + v86) ≤ (((v72 + v74) + v76) + v78) :=
              (show (((v80 + v82) + v84) + v86) ≤ (((v72 + v74) + v76) + v78) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h77) (eqR h79)) (Nat.add_le_add (eqL h87) (eqL h85))) (Nat.add_le_add (Nat.add_le_add (eqL h83) (eqL h81)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h73) (eqR h75))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v86) (left (right rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (left (right (left (right rfl))))) (left (left (right (right (right (right rfl))))))) (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (cat (atVar v72) (atVar v74) (left (right rfl))) (atVar v76) (left (left (right rfl)))) (atVar v78) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (right (right (right (right (right (right (left (left (left (left rfl))))))))))) (right (left (right (left (left (right (right (right (right (right (right (left (left (right (right (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (left (right rfl))) (right (left (right (left rfl))))) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (cat (cat (atVar q) (atVar p) (right (left rfl))) (cat (cat (cat (cat (atVar v80) (atVar v82) (left (right rfl))) (atVar v84) (left (left (right rfl)))) (atVar v86) (left (left (left (right rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (left (right (left (right rfl))))) (right (right (left (left (left (left (right (right rfl))))))))) (left (left (right (right (right (right (right (right (right (right rfl))))))))))) (right (right (left (left (left (right (right (left (left (right (right (right (right (right (right (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
            rw [e7,e53]
            exact ⟨⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨hs1, ⟨hs3, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨p17, ⟨(Or.inr p19), ⟨(Or.inr p21), ⟨(Or.inl p22), ⟨(Or.inl p23), ⟨(Or.inl p24), (Or.inl p25)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
                (extBox (Nat.le_antisymm p54 p55) (Nat.le_antisymm p56 p57) (Nat.le_antisymm p58 p59) (Nat.le_antisymm p60 p61) (Nat.le_antisymm p62 p63) (Nat.le_antisymm p64 p65) (Nat.le_antisymm p66 p67) (Nat.le_antisymm p68 p69) (Nat.le_antisymm p70 p71)),
                rfl,
                (Nat.le_antisymm p88 p89)⟩
      · intro hs3
        refine altLe ((v + 4) + 1) (r + 3) ?_ ?_
        · intro hs4
          let y5 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(q + 2),(p + 1),(s + 4),(r + 3),(h + 4)⟩
          have e6 : links l = y5 := by
            unfold links
            exact (ifL hs1 (ifR (noLe hs2) (ifR (noLe hs3) (ifL hs4 rfl))))
          have p7 : 1 ≤ (x + 1) :=
            (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
          have p8 : ((x + 1) + 1) ≤ (y + 2) :=
            (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p9 : ((y + 2) + 1) ≤ (z + 3) :=
            (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs3 hyp.2.2.2.1) (Nat.add_le_add hs1 bad0)) 1 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right (left rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          have p10 : ((z + 3) + 1) ≤ (v + 4) :=
            (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p11 : ((x + 1) + 1) ≤ (q + 2) :=
            (show ((x + 1) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs1 hyp.1)) 2 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar x) (right (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (left (left (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p12 : ((z + 3) + 1) ≤ (s + 4) :=
            (show ((z + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p13 : (q + 2) ≤ (h + 4) :=
            (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p14 : (p + 1) ≤ (h + 4) :=
            (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) (Nat.add_le_add hs4 (Nat.add_le_add hyp.2.2.1 hs2))) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right rfl)))) (left (right (left (left (right (right rfl))))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar v) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (right (right rfl)))) (left (left (right (left (right (right rfl))))))) (atConst 4) (left (left (left (left (left (left rfl))))))))))
          have p15 : (s + 4) ≤ (h + 4) :=
            (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p16 : (r + 3) ≤ (h + 4) :=
            (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p17 : ((y + 2) + 1) ≤ (q + 2) :=
            (show ((y + 2) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.1 hs1)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p18 : ((p + 1) + 1) ≤ (q + 2) :=
            (show ((p + 1) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.1 bad0) 0 (cat (atVar p) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p19 : (q + 2) ≤ (z + 3) :=
            (show (q + 2) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p20 : (q + 2) ≤ (v + 4) :=
            (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs3 (Nat.add_le_add bad0 hyp.2.2.1)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p21 : (p + 1) ≤ (z + 3) :=
            (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs3 (Nat.add_le_add hyp.2.2.2.1 bad0)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p22 : (p + 1) ≤ (v + 4) :=
            (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs3 hyp.2.2.2.1) (Nat.add_le_add bad0 hyp.2.2.1)) 2 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v) (left (right rfl))) (right (left (right (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p23 : ((v + 4) + 1) ≤ (s + 4) :=
            (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p24 : ((r + 3) + 1) ≤ (s + 4) :=
            (show ((r + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (atConst 1) (left (left rfl))))))
          let v25 := ((x + 1) - 1)
          have h26 : ((1 + v25) = (x + 1)) := rejoin p7
          have p27 : 2 ≤ (y + 2) :=
            (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
          let v28 := ((y + 2) - 2)
          have h29 : ((2 + v28) = (y + 2)) := rejoin p27
          have p30 : 3 ≤ (z + 3) :=
            (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs3) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add hs1 (Nat.zero_le y)))) 1 (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atConst 3) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right rfl)) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (left (right rfl)))) (right (right (right (left rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          let v31 := ((z + 3) - 3)
          have h32 : ((3 + v31) = (z + 3)) := rejoin p30
          have p33 : 4 ≤ (v + 4) :=
            (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
          let v34 := ((v + 4) - 4)
          have h35 : ((4 + v34) = (v + 4)) := rejoin p33
          have p36 : 1 ≤ (p + 1) :=
            (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs1 (Nat.zero_le y))) 2 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
          let v37 := ((p + 1) - 1)
          have h38 : ((1 + v37) = (p + 1)) := rejoin p36
          have p39 : 2 ≤ (q + 2) :=
            (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs1 (Nat.zero_le y))) 2 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (right rfl)))) (cat (cat (cat (atConst 2) (atVar q) (right rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (left (right rfl)))) (atConst 3) (left (left (left rfl)))))))
          let v40 := ((q + 2) - 2)
          have h41 : ((2 + v40) = (q + 2)) := rejoin p39
          have p42 : 3 ≤ (r + 3) :=
            (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs4 (Nat.zero_le v))) 2 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 3) (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
          let v43 := ((r + 3) - 3)
          have h44 : ((3 + v43) = (r + 3)) := rejoin p42
          have p45 : 4 ≤ (s + 4) :=
            (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le s)) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar s) (right rfl)) (atConst 1) (left rfl)))))
          let v46 := ((s + 4) - 4)
          have h47 : ((4 + v46) = (s + 4)) := rejoin p45
          have p48 : 4 ≤ (h + 4) :=
            (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
          let v49 := ((h + 4) - 4)
          have h50 : ((4 + v49) = (h + 4)) := rejoin p48
          let y51 : Box := ⟨v25,v28,v31,v34,v37,v40,v43,v46,v49⟩
          have e52 : coords y5 = y51 := by
            unfold coords
            exact (ifL p17 (ifR (noLe hs2) (ifR (noLe hs3) (ifL p23 rfl))))
          have p53 : v25 ≤ x :=
            (show v25 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h26) bad0) 0 (cat (cat (atConst 1) (atVar v25) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v25) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p54 : x ≤ v25 :=
            (show x ≤ v25 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h26)) 0 (cat (cat (atVar v25) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v25) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p55 : v28 ≤ y :=
            (show v28 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h29) bad0) 0 (cat (cat (atConst 2) (atVar v28) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v28) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p56 : y ≤ v28 :=
            (show y ≤ v28 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h29)) 0 (cat (cat (atVar v28) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v28) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p57 : v31 ≤ z :=
            (show v31 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h32) bad0) 0 (cat (cat (atConst 3) (atVar v31) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v31) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p58 : z ≤ v31 :=
            (show z ≤ v31 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h32)) 0 (cat (cat (atVar v31) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v31) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p59 : v34 ≤ v :=
            (show v34 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h35) bad0) 0 (cat (cat (atConst 4) (atVar v34) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v34) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p60 : v ≤ v34 :=
            (show v ≤ v34 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h35)) 0 (cat (cat (atVar v34) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v34) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p61 : v37 ≤ p :=
            (show v37 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h38) bad0) 0 (cat (cat (atConst 1) (atVar v37) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v37) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p62 : p ≤ v37 :=
            (show p ≤ v37 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h38)) 0 (cat (cat (atVar v37) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v37) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p63 : v40 ≤ q :=
            (show v40 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h41) bad0) 0 (cat (cat (atConst 2) (atVar v40) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v40) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p64 : q ≤ v40 :=
            (show q ≤ v40 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h41)) 0 (cat (cat (atVar v40) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v40) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p65 : v43 ≤ r :=
            (show v43 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h44) bad0) 0 (cat (cat (atConst 3) (atVar v43) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v43) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p66 : r ≤ v43 :=
            (show r ≤ v43 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h44)) 0 (cat (cat (atVar v43) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v43) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p67 : v46 ≤ s :=
            (show v46 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h47) bad0) 0 (cat (cat (atConst 4) (atVar v46) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v46) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p68 : s ≤ v46 :=
            (show s ≤ v46 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h47)) 0 (cat (cat (atVar v46) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v46) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p69 : v49 ≤ h :=
            (show v49 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h50) bad0) 0 (cat (cat (atConst 4) (atVar v49) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v49) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p70 : h ≤ v49 :=
            (show h ≤ v49 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h50)) 0 (cat (cat (atVar v49) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v49) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          let v71 := ((q + 2) - ((x + 1) + 1))
          have h72 : ((((x + 1) + 1) + v71) = (q + 2)) := rejoin p11
          let v73 := ((p + 1) - ((y + 2) + 1))
          have h74 : ((((y + 2) + 1) + v73) = (p + 1)) := rejoin hs1
          let v75 := ((s + 4) - ((z + 3) + 1))
          have h76 : ((((z + 3) + 1) + v75) = (s + 4)) := rejoin p12
          let v77 := ((r + 3) - ((v + 4) + 1))
          have h78 : ((((v + 4) + 1) + v77) = (r + 3)) := rejoin hs4
          let v79 := (p - (x + 1))
          have h80 : (((x + 1) + v79) = p) := rejoin hyp.2.2.2.2.2.2.2.1
          let v81 := (q - (y + 1))
          have h82 : (((y + 1) + v81) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
          let v83 := (r - (z + 1))
          have h84 : (((z + 1) + v83) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
          let v85 := (s - (v + 1))
          have h86 : (((v + 1) + v85) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
          have p87 : (((v71 + v73) + v75) + v77) ≤ (((v79 + v81) + v83) + v85) :=
            (show (((v71 + v73) + v75) + v77) ≤ (((v79 + v81) + v83) + v85) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h82) (eqR h84)) (Nat.add_le_add (eqR h86) (eqL h78))) (Nat.add_le_add (Nat.add_le_add (eqL h76) (eqL h74)) (Nat.add_le_add (eqL h72) (Nat.add_le_add bad0 (eqR h80))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v71) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v79) (atVar v81) (left (right rfl))) (atVar v83) (left (left (right rfl)))) (atVar v85) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v85) (left (right rfl))) (cat (atVar r) (atConst 3) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (cat (cat (cat (atVar v71) (atVar v73) (left (right rfl))) (atVar v75) (left (left (right rfl)))) (atVar v77) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (left (right (left (right (right (right (right (right (right rfl)))))))))) (right (right (left (right (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          have p88 : (((v79 + v81) + v83) + v85) ≤ (((v71 + v73) + v75) + v77) :=
            (show (((v79 + v81) + v83) + v85) ≤ (((v71 + v73) + v75) + v77) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h78) (eqR h76)) (Nat.add_le_add (eqL h86) (eqL h84))) (Nat.add_le_add (Nat.add_le_add (eqL h82) (eqL h80)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h72) (eqR h74))))) 0 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v85) (left (right rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (left (right (left (right rfl))))) (left (left (right (right (right (right rfl))))))) (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (cat (atVar v71) (atVar v73) (left (right rfl))) (atVar v75) (left (left (right rfl)))) (atVar v77) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (right (right (right (right (right (right (left (left (left (left rfl))))))))))) (right (right (left (left (left (right (right (right (right (right (right (left (left (right (right (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (left (right (left (right rfl))))) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (cat (cat (atVar q) (atVar p) (right (left rfl))) (cat (cat (cat (cat (atVar v79) (atVar v81) (left (right rfl))) (atVar v83) (left (left (right rfl)))) (atVar v85) (left (left (left (right rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v71) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (left (right (left (right rfl))))) (right (right (left (left (left (left (right (right rfl))))))))) (left (left (right (right (right (right (right (right (right (right rfl))))))))))) (right (right (left (left (left (right (right (left (left (right (right (right (right (right (right (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          rw [e6,e52]
          exact ⟨⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨hs1, ⟨p12, ⟨hs4, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨(Or.inr p18), ⟨(Or.inl p19), ⟨(Or.inl p20), ⟨(Or.inl p21), ⟨(Or.inl p22), (Or.inr p24)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
              (extBox (Nat.le_antisymm p53 p54) (Nat.le_antisymm p55 p56) (Nat.le_antisymm p57 p58) (Nat.le_antisymm p59 p60) (Nat.le_antisymm p61 p62) (Nat.le_antisymm p63 p64) (Nat.le_antisymm p65 p66) (Nat.le_antisymm p67 p68) (Nat.le_antisymm p69 p70)),
              rfl,
              (Nat.le_antisymm p87 p88)⟩
        · intro hs4
          let y5 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(q + 2),(p + 1),(r + 3),(s + 4),(h + 4)⟩
          have e6 : links l = y5 := by
            unfold links
            exact (ifL hs1 (ifR (noLe hs2) (ifR (noLe hs3) (ifR (noLe hs4) rfl))))
          have p7 : 1 ≤ (x + 1) :=
            (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
          have p8 : ((x + 1) + 1) ≤ (y + 2) :=
            (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p9 : ((y + 2) + 1) ≤ (z + 3) :=
            (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs3 hyp.2.2.2.1) (Nat.add_le_add hs1 bad0)) 1 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right (left rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          have p10 : ((z + 3) + 1) ≤ (v + 4) :=
            (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p11 : ((x + 1) + 1) ≤ (q + 2) :=
            (show ((x + 1) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs1 hyp.1)) 2 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar x) (right (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (left (left (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p12 : ((z + 3) + 1) ≤ (r + 3) :=
            (show ((z + 3) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p13 : ((v + 4) + 1) ≤ (s + 4) :=
            (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p14 : (q + 2) ≤ (h + 4) :=
            (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p15 : (p + 1) ≤ (h + 4) :=
            (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 (Nat.add_le_add hyp.2.2.1 hs2))) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (atVar z) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right rfl)))) (left (right (left (right (right rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (atConst 3) (left (left (left (left (left rfl)))))))))
          have p16 : (r + 3) ≤ (h + 4) :=
            (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p17 : (s + 4) ≤ (h + 4) :=
            (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p18 : ((y + 2) + 1) ≤ (q + 2) :=
            (show ((y + 2) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.1 hs1)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p19 : ((p + 1) + 1) ≤ (q + 2) :=
            (show ((p + 1) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.1 bad0) 0 (cat (atVar p) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p20 : (q + 2) ≤ (z + 3) :=
            (show (q + 2) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p21 : (q + 2) ≤ (v + 4) :=
            (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs4 hyp.2.2.2.2.1)) 1 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p22 : (p + 1) ≤ (z + 3) :=
            (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs3 (Nat.add_le_add hyp.2.2.2.1 bad0)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p23 : (p + 1) ≤ (v + 4) :=
            (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.1 hs2)) 1 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (left (right rfl)))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar v) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p24 : (r + 3) ≤ (v + 4) :=
            (show (r + 3) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs4) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          let v25 := ((x + 1) - 1)
          have h26 : ((1 + v25) = (x + 1)) := rejoin p7
          have p27 : 2 ≤ (y + 2) :=
            (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
          let v28 := ((y + 2) - 2)
          have h29 : ((2 + v28) = (y + 2)) := rejoin p27
          have p30 : 3 ≤ (z + 3) :=
            (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs3) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add hs1 (Nat.zero_le y)))) 1 (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atConst 3) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right rfl)) (cat (atVar q) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (left (right rfl)))) (right (right (right (left rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          let v31 := ((z + 3) - 3)
          have h32 : ((3 + v31) = (z + 3)) := rejoin p30
          have p33 : 4 ≤ (v + 4) :=
            (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
          let v34 := ((v + 4) - 4)
          have h35 : ((4 + v34) = (v + 4)) := rejoin p33
          have p36 : 1 ≤ (p + 1) :=
            (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs1 (Nat.zero_le y))) 2 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
          let v37 := ((p + 1) - 1)
          have h38 : ((1 + v37) = (p + 1)) := rejoin p36
          have p39 : 2 ≤ (q + 2) :=
            (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.1) (Nat.add_le_add hs1 (Nat.zero_le y))) 2 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (right rfl)))) (cat (cat (cat (atConst 2) (atVar q) (right rfl)) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar y) (left (right rfl))) (right (left (right rfl)))) (atConst 3) (left (left (left rfl)))))))
          let v40 := ((q + 2) - 2)
          have h41 : ((2 + v40) = (q + 2)) := rejoin p39
          have p42 : 3 ≤ (r + 3) :=
            (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le r)) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar r) (right rfl)) (atConst 1) (left rfl)))))
          let v43 := ((r + 3) - 3)
          have h44 : ((3 + v43) = (r + 3)) := rejoin p42
          have p45 : 4 ≤ (s + 4) :=
            (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le s)) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar s) (right rfl)) (atConst 1) (left rfl)))))
          let v46 := ((s + 4) - 4)
          have h47 : ((4 + v46) = (s + 4)) := rejoin p45
          have p48 : 4 ≤ (h + 4) :=
            (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
          let v49 := ((h + 4) - 4)
          have h50 : ((4 + v49) = (h + 4)) := rejoin p48
          let y51 : Box := ⟨v25,v28,v31,v34,v37,v40,v43,v46,v49⟩
          have e52 : coords y5 = y51 := by
            unfold coords
            exact (ifL p18 (ifR (noLe hs2) (ifR (noLe hs3) (ifR (noLe hs4) rfl))))
          have p53 : v25 ≤ x :=
            (show v25 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h26) bad0) 0 (cat (cat (atConst 1) (atVar v25) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v25) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p54 : x ≤ v25 :=
            (show x ≤ v25 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h26)) 0 (cat (cat (atVar v25) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v25) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p55 : v28 ≤ y :=
            (show v28 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h29) bad0) 0 (cat (cat (atConst 2) (atVar v28) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v28) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p56 : y ≤ v28 :=
            (show y ≤ v28 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h29)) 0 (cat (cat (atVar v28) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v28) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p57 : v31 ≤ z :=
            (show v31 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h32) bad0) 0 (cat (cat (atConst 3) (atVar v31) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v31) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p58 : z ≤ v31 :=
            (show z ≤ v31 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h32)) 0 (cat (cat (atVar v31) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v31) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p59 : v34 ≤ v :=
            (show v34 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h35) bad0) 0 (cat (cat (atConst 4) (atVar v34) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v34) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p60 : v ≤ v34 :=
            (show v ≤ v34 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h35)) 0 (cat (cat (atVar v34) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v34) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p61 : v37 ≤ p :=
            (show v37 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h38) bad0) 0 (cat (cat (atConst 1) (atVar v37) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v37) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p62 : p ≤ v37 :=
            (show p ≤ v37 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h38)) 0 (cat (cat (atVar v37) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v37) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p63 : v40 ≤ q :=
            (show v40 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h41) bad0) 0 (cat (cat (atConst 2) (atVar v40) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v40) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p64 : q ≤ v40 :=
            (show q ≤ v40 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h41)) 0 (cat (cat (atVar v40) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v40) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p65 : v43 ≤ r :=
            (show v43 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h44) bad0) 0 (cat (cat (atConst 3) (atVar v43) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v43) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p66 : r ≤ v43 :=
            (show r ≤ v43 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h44)) 0 (cat (cat (atVar v43) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v43) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p67 : v46 ≤ s :=
            (show v46 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h47) bad0) 0 (cat (cat (atConst 4) (atVar v46) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v46) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p68 : s ≤ v46 :=
            (show s ≤ v46 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h47)) 0 (cat (cat (atVar v46) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v46) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p69 : v49 ≤ h :=
            (show v49 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h50) bad0) 0 (cat (cat (atConst 4) (atVar v49) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v49) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p70 : h ≤ v49 :=
            (show h ≤ v49 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h50)) 0 (cat (cat (atVar v49) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v49) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          let v71 := ((q + 2) - ((x + 1) + 1))
          have h72 : ((((x + 1) + 1) + v71) = (q + 2)) := rejoin p11
          let v73 := ((p + 1) - ((y + 2) + 1))
          have h74 : ((((y + 2) + 1) + v73) = (p + 1)) := rejoin hs1
          let v75 := ((r + 3) - ((z + 3) + 1))
          have h76 : ((((z + 3) + 1) + v75) = (r + 3)) := rejoin p12
          let v77 := ((s + 4) - ((v + 4) + 1))
          have h78 : ((((v + 4) + 1) + v77) = (s + 4)) := rejoin p13
          let v79 := (p - (x + 1))
          have h80 : (((x + 1) + v79) = p) := rejoin hyp.2.2.2.2.2.2.2.1
          let v81 := (q - (y + 1))
          have h82 : (((y + 1) + v81) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
          let v83 := (r - (z + 1))
          have h84 : (((z + 1) + v83) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
          let v85 := (s - (v + 1))
          have h86 : (((v + 1) + v85) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
          have p87 : (((v71 + v73) + v75) + v77) ≤ (((v79 + v81) + v83) + v85) :=
            (show (((v71 + v73) + v75) + v77) ≤ (((v79 + v81) + v83) + v85) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h82) (eqR h84)) (Nat.add_le_add (eqR h86) (eqL h78))) (Nat.add_le_add (Nat.add_le_add (eqL h76) (eqL h74)) (Nat.add_le_add (eqL h72) (Nat.add_le_add bad0 (eqR h80))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v71) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v79) (atVar v81) (left (right rfl))) (atVar v83) (left (left (right rfl)))) (atVar v85) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v85) (left (right rfl))) (cat (atVar s) (atConst 4) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (cat (cat (cat (atVar v71) (atVar v73) (left (right rfl))) (atVar v75) (left (left (right rfl)))) (atVar v77) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (left (right (left (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          have p88 : (((v79 + v81) + v83) + v85) ≤ (((v71 + v73) + v75) + v77) :=
            (show (((v79 + v81) + v83) + v85) ≤ (((v71 + v73) + v75) + v77) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h76) (eqR h78)) (Nat.add_le_add (eqL h86) (eqL h84))) (Nat.add_le_add (Nat.add_le_add (eqL h82) (eqL h80)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h72) (eqR h74))))) 0 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v85) (left (right rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (left (right (left (right rfl))))) (left (left (right (right (right (right rfl))))))) (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (cat (atVar v71) (atVar v73) (left (right rfl))) (atVar v75) (left (left (right rfl)))) (atVar v77) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (right (right (right (right (right (right (left (left (left (left rfl))))))))))) (right (right (left (left (left (right (right (right (right (right (right (left (left (right (right (left rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (left (right rfl))) (right (left (right (left rfl))))) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left (left (left (left rfl))))))) (cat (cat (atVar q) (atVar p) (right (left rfl))) (cat (cat (cat (cat (atVar v79) (atVar v81) (left (right rfl))) (atVar v83) (left (left (right rfl)))) (atVar v85) (left (left (left (right rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v71) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (left (right (left (right rfl))))) (right (right (left (left (left (left (right (right rfl))))))))) (left (left (right (right (right (right (right (right (right (right rfl))))))))))) (right (right (left (left (left (right (right (left (left (right (right (right (right (right (right (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          rw [e6,e52]
          exact ⟨⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨hs1, ⟨p12, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨p17, ⟨(Or.inr p19), ⟨(Or.inl p20), ⟨(Or.inl p21), ⟨(Or.inl p22), ⟨(Or.inl p23), (Or.inl p24)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
              (extBox (Nat.le_antisymm p53 p54) (Nat.le_antisymm p55 p56) (Nat.le_antisymm p57 p58) (Nat.le_antisymm p59 p60) (Nat.le_antisymm p61 p62) (Nat.le_antisymm p63 p64) (Nat.le_antisymm p65 p66) (Nat.le_antisymm p67 p68) (Nat.le_antisymm p69 p70)),
              rfl,
              (Nat.le_antisymm p87 p88)⟩
  · intro hs1
    refine altLe ((z + 3) + 1) (q + 2) ?_ ?_
    · intro hs2
      refine altLe ((v + 4) + 1) (q + 2) ?_ ?_
      · intro hs3
        let y4 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(p + 1),(s + 4),(r + 3),(q + 2),(h + 4)⟩
        have e5 : links l = y4 := by
          unfold links
          exact (ifR (noLe hs1) (ifL hs2 (ifL hs3 rfl)))
        have p6 : 1 ≤ (x + 1) :=
          (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
        have p7 : ((x + 1) + 1) ≤ (y + 2) :=
          (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p8 : ((y + 2) + 1) ≤ (z + 3) :=
          (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p9 : ((z + 3) + 1) ≤ (v + 4) :=
          (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p10 : ((x + 1) + 1) ≤ (p + 1) :=
          (show ((x + 1) + 1) ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p11 : ((y + 2) + 1) ≤ (s + 4) :=
          (show ((y + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) (Nat.add_le_add hs3 (Nat.add_le_add hyp.2.2.1 hyp.2.1))) 4 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atVar y) (right (left rfl))) (left (right (right rfl)))) (left (left (left (right (right (right rfl))))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left rfl)))) (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar v) (atVar z) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (left (right rfl))))))) (atConst 5) (left (left (left (left (left (left rfl))))))))))
        have p12 : ((z + 3) + 1) ≤ (r + 3) :=
          (show ((z + 3) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hs3 hyp.2.2.1)) 2 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (left (right (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p13 : (p + 1) ≤ (h + 4) :=
          (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1))) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
        have p14 : (s + 4) ≤ (h + 4) :=
          (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p15 : (r + 3) ≤ (h + 4) :=
          (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 1 (cat (atVar r) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar s) (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar h) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p16 : (q + 2) ≤ (h + 4) :=
          (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1) (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 2 (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atVar s) (atVar r) (right (left rfl))) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p17 : (p + 1) ≤ (y + 2) :=
          (show (p + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p18 : (p + 1) ≤ (z + 3) :=
          (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 (Nat.add_le_add hs1 bad0)) 1 (cat (atVar y) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p19 : (p + 1) ≤ (v + 4) :=
          (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.1 hs1) (Nat.add_le_add bad0 hyp.2.2.1)) 2 (cat (cat (atVar y) (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v) (left (right rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p20 : ((z + 3) + 1) ≤ (s + 4) :=
          (show ((z + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hs3 hyp.2.2.1))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (right (left (left (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right (left rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
        have p21 : ((r + 3) + 1) ≤ (s + 4) :=
          (show ((r + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.1 bad0) 0 (cat (atVar r) (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar s) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p22 : ((v + 4) + 1) ≤ (s + 4) :=
          (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 hs3)) 2 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p23 : ((q + 2) + 1) ≤ (s + 4) :=
          (show ((q + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 bad0)) 1 (cat (atVar r) (cat (atVar q) (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar s) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p24 : ((v + 4) + 1) ≤ (r + 3) :=
          (show ((v + 4) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hs3)) 1 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p25 : ((q + 2) + 1) ≤ (r + 3) :=
          (show ((q + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.1 bad0) 0 (cat (atVar q) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        let v26 := ((x + 1) - 1)
        have h27 : ((1 + v26) = (x + 1)) := rejoin p6
        have p28 : 2 ≤ (y + 2) :=
          (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
        let v29 := ((y + 2) - 2)
        have h30 : ((2 + v29) = (y + 2)) := rejoin p28
        have p31 : 3 ≤ (z + 3) :=
          (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
        let v32 := ((z + 3) - 3)
        have h33 : ((3 + v32) = (z + 3)) := rejoin p31
        have p34 : 4 ≤ (v + 4) :=
          (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
        let v35 := ((v + 4) - 4)
        have h36 : ((4 + v35) = (v + 4)) := rejoin p34
        have p37 : 1 ≤ (p + 1) :=
          (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.2.1 (Nat.zero_le x))) 1 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (atVar p) (atVar x) (left (right rfl))) (right (right rfl))) (atConst 2) (left (left rfl))))))
        let v38 := ((p + 1) - 1)
        have h39 : ((1 + v38) = (p + 1)) := rejoin p37
        have p40 : 2 ≤ (q + 2) :=
          (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (Nat.zero_le v))) 3 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 2) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (right rfl))) (atConst 4) (left (left rfl))))))
        let v41 := ((q + 2) - 2)
        have h42 : ((2 + v41) = (q + 2)) := rejoin p40
        have p43 : 3 ≤ (r + 3) :=
          (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hs3 (Nat.zero_le v))) 3 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (right rfl)))) (cat (cat (cat (atConst 3) (atVar r) (right rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (atConst 4) (left (left (left rfl)))))))
        let v44 := ((r + 3) - 3)
        have h45 : ((3 + v44) = (r + 3)) := rejoin p43
        have p46 : 4 ≤ (s + 4) :=
          (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hs3 (Nat.zero_le v)))) 3 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 4) (atVar s) (right rfl)) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
        let v47 := ((s + 4) - 4)
        have h48 : ((4 + v47) = (s + 4)) := rejoin p46
        have p49 : 4 ≤ (h + 4) :=
          (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
        let v50 := ((h + 4) - 4)
        have h51 : ((4 + v50) = (h + 4)) := rejoin p49
        let y52 : Box := ⟨v26,v29,v32,v35,v38,v41,v44,v47,v50⟩
        have e53 : coords y4 = y52 := by
          unfold coords
          exact (ifR (noLe hs1) (ifL p20 (ifL p24 rfl)))
        have p54 : v26 ≤ x :=
          (show v26 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h27) bad0) 0 (cat (cat (atConst 1) (atVar v26) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v26) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p55 : x ≤ v26 :=
          (show x ≤ v26 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h27)) 0 (cat (cat (atVar v26) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v26) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p56 : v29 ≤ y :=
          (show v29 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h30) bad0) 0 (cat (cat (atConst 2) (atVar v29) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v29) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p57 : y ≤ v29 :=
          (show y ≤ v29 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h30)) 0 (cat (cat (atVar v29) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v29) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p58 : v32 ≤ z :=
          (show v32 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h33) bad0) 0 (cat (cat (atConst 3) (atVar v32) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v32) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p59 : z ≤ v32 :=
          (show z ≤ v32 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h33)) 0 (cat (cat (atVar v32) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v32) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p60 : v35 ≤ v :=
          (show v35 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h36) bad0) 0 (cat (cat (atConst 4) (atVar v35) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v35) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p61 : v ≤ v35 :=
          (show v ≤ v35 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h36)) 0 (cat (cat (atVar v35) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v35) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p62 : v38 ≤ p :=
          (show v38 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h39) bad0) 0 (cat (cat (atConst 1) (atVar v38) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v38) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p63 : p ≤ v38 :=
          (show p ≤ v38 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h39)) 0 (cat (cat (atVar v38) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v38) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p64 : v41 ≤ q :=
          (show v41 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h42) bad0) 0 (cat (cat (atConst 2) (atVar v41) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v41) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p65 : q ≤ v41 :=
          (show q ≤ v41 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h42)) 0 (cat (cat (atVar v41) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v41) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p66 : v44 ≤ r :=
          (show v44 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h45) bad0) 0 (cat (cat (atConst 3) (atVar v44) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v44) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p67 : r ≤ v44 :=
          (show r ≤ v44 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h45)) 0 (cat (cat (atVar v44) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v44) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p68 : v47 ≤ s :=
          (show v47 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h48) bad0) 0 (cat (cat (atConst 4) (atVar v47) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v47) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p69 : s ≤ v47 :=
          (show s ≤ v47 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h48)) 0 (cat (cat (atVar v47) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v47) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p70 : v50 ≤ h :=
          (show v50 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h51) bad0) 0 (cat (cat (atConst 4) (atVar v50) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v50) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p71 : h ≤ v50 :=
          (show h ≤ v50 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h51)) 0 (cat (cat (atVar v50) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v50) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        let v72 := ((p + 1) - ((x + 1) + 1))
        have h73 : ((((x + 1) + 1) + v72) = (p + 1)) := rejoin p10
        let v74 := ((s + 4) - ((y + 2) + 1))
        have h75 : ((((y + 2) + 1) + v74) = (s + 4)) := rejoin p11
        let v76 := ((r + 3) - ((z + 3) + 1))
        have h77 : ((((z + 3) + 1) + v76) = (r + 3)) := rejoin p12
        let v78 := ((q + 2) - ((v + 4) + 1))
        have h79 : ((((v + 4) + 1) + v78) = (q + 2)) := rejoin hs3
        let v80 := (p - (x + 1))
        have h81 : (((x + 1) + v80) = p) := rejoin hyp.2.2.2.2.2.2.2.1
        let v82 := (q - (y + 1))
        have h83 : (((y + 1) + v82) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
        let v84 := (r - (z + 1))
        have h85 : (((z + 1) + v84) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
        let v86 := (s - (v + 1))
        have h87 : (((v + 1) + v86) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
        have p88 : (((v72 + v74) + v76) + v78) ≤ (((v80 + v82) + v84) + v86) :=
          (show (((v72 + v74) + v76) + v78) ≤ (((v80 + v82) + v84) + v86) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h83) (eqR h85)) (Nat.add_le_add (eqR h87) (eqL h79))) (Nat.add_le_add (Nat.add_le_add (eqL h77) (eqL h75)) (Nat.add_le_add (eqL h73) (Nat.add_le_add bad0 (eqR h81))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v80) (atVar v82) (left (right rfl))) (atVar v84) (left (left (right rfl)))) (atVar v86) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v86) (left (right rfl))) (cat (atVar q) (atConst 2) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar v72) (atVar v74) (left (right rfl))) (atVar v76) (left (left (right rfl)))) (atVar v78) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (left (right (right (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
        have p89 : (((v80 + v82) + v84) + v86) ≤ (((v72 + v74) + v76) + v78) :=
          (show (((v80 + v82) + v84) + v86) ≤ (((v72 + v74) + v76) + v78) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h79) (eqR h77)) (Nat.add_le_add (eqR h75) (eqL h87))) (Nat.add_le_add (Nat.add_le_add (eqL h85) (eqL h83)) (Nat.add_le_add (eqL h81) (Nat.add_le_add bad0 (eqR h73))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v86) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v84) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v72) (atVar v74) (left (right rfl))) (atVar v76) (left (left (right rfl)))) (atVar v78) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atVar p) (atConst 1) (left rfl)) (right (left (left (left (left rfl)))))) (right (right (right (right (right (left (left rfl)))))))) (right (right (right (right (right (right (left (left (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (right (right (right (right (left (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v78) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (atVar s) (right (left (left rfl)))) (right (left (right (left (left (right (left rfl)))))))) (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (cat (atVar v80) (atVar v82) (left (right rfl))) (atVar v84) (left (left (right rfl)))) (atVar v86) (left (left (left (right rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (right (left (left (left (left (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (left (left (left (right (right (right (right (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
        rw [e5,e53]
        exact ⟨⟨p6, ⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨hs3, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨(Or.inl p17), ⟨(Or.inl p18), ⟨(Or.inl p19), ⟨(Or.inr p21), ⟨(Or.inr p23), (Or.inr p25)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
            (extBox (Nat.le_antisymm p54 p55) (Nat.le_antisymm p56 p57) (Nat.le_antisymm p58 p59) (Nat.le_antisymm p60 p61) (Nat.le_antisymm p62 p63) (Nat.le_antisymm p64 p65) (Nat.le_antisymm p66 p67) (Nat.le_antisymm p68 p69) (Nat.le_antisymm p70 p71)),
            rfl,
            (Nat.le_antisymm p88 p89)⟩
      · intro hs3
        refine altLe ((v + 4) + 1) (r + 3) ?_ ?_
        · intro hs4
          let y5 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(p + 1),(s + 4),(q + 2),(r + 3),(h + 4)⟩
          have e6 : links l = y5 := by
            unfold links
            exact (ifR (noLe hs1) (ifL hs2 (ifR (noLe hs3) (ifL hs4 rfl))))
          have p7 : 1 ≤ (x + 1) :=
            (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
          have p8 : ((x + 1) + 1) ≤ (y + 2) :=
            (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p9 : ((y + 2) + 1) ≤ (z + 3) :=
            (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p10 : ((z + 3) + 1) ≤ (v + 4) :=
            (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p11 : ((x + 1) + 1) ≤ (p + 1) :=
            (show ((x + 1) + 1) ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p12 : ((y + 2) + 1) ≤ (s + 4) :=
            (show ((y + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p13 : (p + 1) ≤ (h + 4) :=
            (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1))) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
          have p14 : (s + 4) ≤ (h + 4) :=
            (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p15 : (q + 2) ≤ (h + 4) :=
            (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p16 : (r + 3) ≤ (h + 4) :=
            (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p17 : (p + 1) ≤ (y + 2) :=
            (show (p + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p18 : (p + 1) ≤ (z + 3) :=
            (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 (Nat.add_le_add hs1 bad0)) 1 (cat (atVar y) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p19 : (p + 1) ≤ (v + 4) :=
            (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 hyp.2.2.2.1)) 1 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p20 : ((z + 3) + 1) ≤ (s + 4) :=
            (show ((z + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p21 : ((q + 2) + 1) ≤ (s + 4) :=
            (show ((q + 2) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 1 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p22 : ((v + 4) + 1) ≤ (s + 4) :=
            (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p23 : ((r + 3) + 1) ≤ (s + 4) :=
            (show ((r + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p24 : (q + 2) ≤ (v + 4) :=
            (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          let v25 := ((x + 1) - 1)
          have h26 : ((1 + v25) = (x + 1)) := rejoin p7
          have p27 : 2 ≤ (y + 2) :=
            (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
          let v28 := ((y + 2) - 2)
          have h29 : ((2 + v28) = (y + 2)) := rejoin p27
          have p30 : 3 ≤ (z + 3) :=
            (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
          let v31 := ((z + 3) - 3)
          have h32 : ((3 + v31) = (z + 3)) := rejoin p30
          have p33 : 4 ≤ (v + 4) :=
            (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
          let v34 := ((v + 4) - 4)
          have h35 : ((4 + v34) = (v + 4)) := rejoin p33
          have p36 : 1 ≤ (p + 1) :=
            (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.2.1 (Nat.zero_le x))) 1 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (atVar p) (atVar x) (left (right rfl))) (right (right rfl))) (atConst 2) (left (left rfl))))))
          let v37 := ((p + 1) - 1)
          have h38 : ((1 + v37) = (p + 1)) := rejoin p36
          have p39 : 2 ≤ (q + 2) :=
            (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs2 (Nat.zero_le z))) 2 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 2) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
          let v40 := ((q + 2) - 2)
          have h41 : ((2 + v40) = (q + 2)) := rejoin p39
          have p42 : 3 ≤ (r + 3) :=
            (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs4 (Nat.zero_le v))) 2 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 3) (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
          let v43 := ((r + 3) - 3)
          have h44 : ((3 + v43) = (r + 3)) := rejoin p42
          have p45 : 4 ≤ (s + 4) :=
            (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le s)) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar s) (right rfl)) (atConst 1) (left rfl)))))
          let v46 := ((s + 4) - 4)
          have h47 : ((4 + v46) = (s + 4)) := rejoin p45
          have p48 : 4 ≤ (h + 4) :=
            (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
          let v49 := ((h + 4) - 4)
          have h50 : ((4 + v49) = (h + 4)) := rejoin p48
          let y51 : Box := ⟨v25,v28,v31,v34,v37,v40,v43,v46,v49⟩
          have e52 : coords y5 = y51 := by
            unfold coords
            exact (ifR (noLe hs1) (ifL p20 (ifR (noLe hs3) (ifL p22 rfl))))
          have p53 : v25 ≤ x :=
            (show v25 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h26) bad0) 0 (cat (cat (atConst 1) (atVar v25) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v25) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p54 : x ≤ v25 :=
            (show x ≤ v25 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h26)) 0 (cat (cat (atVar v25) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v25) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p55 : v28 ≤ y :=
            (show v28 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h29) bad0) 0 (cat (cat (atConst 2) (atVar v28) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v28) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p56 : y ≤ v28 :=
            (show y ≤ v28 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h29)) 0 (cat (cat (atVar v28) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v28) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p57 : v31 ≤ z :=
            (show v31 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h32) bad0) 0 (cat (cat (atConst 3) (atVar v31) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v31) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p58 : z ≤ v31 :=
            (show z ≤ v31 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h32)) 0 (cat (cat (atVar v31) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v31) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p59 : v34 ≤ v :=
            (show v34 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h35) bad0) 0 (cat (cat (atConst 4) (atVar v34) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v34) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p60 : v ≤ v34 :=
            (show v ≤ v34 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h35)) 0 (cat (cat (atVar v34) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v34) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p61 : v37 ≤ p :=
            (show v37 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h38) bad0) 0 (cat (cat (atConst 1) (atVar v37) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v37) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p62 : p ≤ v37 :=
            (show p ≤ v37 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h38)) 0 (cat (cat (atVar v37) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v37) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p63 : v40 ≤ q :=
            (show v40 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h41) bad0) 0 (cat (cat (atConst 2) (atVar v40) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v40) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p64 : q ≤ v40 :=
            (show q ≤ v40 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h41)) 0 (cat (cat (atVar v40) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v40) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p65 : v43 ≤ r :=
            (show v43 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h44) bad0) 0 (cat (cat (atConst 3) (atVar v43) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v43) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p66 : r ≤ v43 :=
            (show r ≤ v43 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h44)) 0 (cat (cat (atVar v43) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v43) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p67 : v46 ≤ s :=
            (show v46 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h47) bad0) 0 (cat (cat (atConst 4) (atVar v46) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v46) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p68 : s ≤ v46 :=
            (show s ≤ v46 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h47)) 0 (cat (cat (atVar v46) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v46) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p69 : v49 ≤ h :=
            (show v49 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h50) bad0) 0 (cat (cat (atConst 4) (atVar v49) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v49) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p70 : h ≤ v49 :=
            (show h ≤ v49 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h50)) 0 (cat (cat (atVar v49) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v49) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          let v71 := ((p + 1) - ((x + 1) + 1))
          have h72 : ((((x + 1) + 1) + v71) = (p + 1)) := rejoin p11
          let v73 := ((s + 4) - ((y + 2) + 1))
          have h74 : ((((y + 2) + 1) + v73) = (s + 4)) := rejoin p12
          let v75 := ((q + 2) - ((z + 3) + 1))
          have h76 : ((((z + 3) + 1) + v75) = (q + 2)) := rejoin hs2
          let v77 := ((r + 3) - ((v + 4) + 1))
          have h78 : ((((v + 4) + 1) + v77) = (r + 3)) := rejoin hs4
          let v79 := (p - (x + 1))
          have h80 : (((x + 1) + v79) = p) := rejoin hyp.2.2.2.2.2.2.2.1
          let v81 := (q - (y + 1))
          have h82 : (((y + 1) + v81) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
          let v83 := (r - (z + 1))
          have h84 : (((z + 1) + v83) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
          let v85 := (s - (v + 1))
          have h86 : (((v + 1) + v85) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
          have p87 : (((v71 + v73) + v75) + v77) ≤ (((v79 + v81) + v83) + v85) :=
            (show (((v71 + v73) + v75) + v77) ≤ (((v79 + v81) + v83) + v85) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h82) (eqR h84)) (Nat.add_le_add (eqR h86) (eqL h78))) (Nat.add_le_add (Nat.add_le_add (eqL h76) (eqL h74)) (Nat.add_le_add (eqL h72) (Nat.add_le_add bad0 (eqR h80))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v71) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v79) (atVar v81) (left (right rfl))) (atVar v83) (left (left (right rfl)))) (atVar v85) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v85) (left (right rfl))) (cat (atVar r) (atConst 3) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar v71) (atVar v73) (left (right rfl))) (atVar v75) (left (left (right rfl)))) (atVar v77) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (right (left (right (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          have p88 : (((v79 + v81) + v83) + v85) ≤ (((v71 + v73) + v75) + v77) :=
            (show (((v79 + v81) + v83) + v85) ≤ (((v71 + v73) + v75) + v77) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h76) (eqR h78)) (Nat.add_le_add (eqR h74) (eqL h86))) (Nat.add_le_add (Nat.add_le_add (eqL h84) (eqL h82)) (Nat.add_le_add (eqL h80) (Nat.add_le_add bad0 (eqR h72))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v85) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v71) (atVar v73) (left (right rfl))) (atVar v75) (left (left (right rfl)))) (atVar v77) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atVar p) (atConst 1) (left rfl)) (right (left (left (left (left rfl)))))) (right (right (right (right (right (left (left rfl)))))))) (right (right (right (right (right (right (left (left (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (right (right (right (right (left (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (atVar s) (right (left (left rfl)))) (right (left (right (left (left (right (left rfl)))))))) (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (cat (atVar v79) (atVar v81) (left (right rfl))) (atVar v83) (left (left (right rfl)))) (atVar v85) (left (left (left (right rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v71) (right (left rfl))) (right (left (left (left (left (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (left (left (left (right (right (right (right (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          rw [e6,e52]
          exact ⟨⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨hs2, ⟨hs4, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨(Or.inl p17), ⟨(Or.inl p18), ⟨(Or.inl p19), ⟨(Or.inr p21), ⟨(Or.inr p23), (Or.inl p24)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
              (extBox (Nat.le_antisymm p53 p54) (Nat.le_antisymm p55 p56) (Nat.le_antisymm p57 p58) (Nat.le_antisymm p59 p60) (Nat.le_antisymm p61 p62) (Nat.le_antisymm p63 p64) (Nat.le_antisymm p65 p66) (Nat.le_antisymm p67 p68) (Nat.le_antisymm p69 p70)),
              rfl,
              (Nat.le_antisymm p87 p88)⟩
        · intro hs4
          let y5 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(p + 1),(r + 3),(q + 2),(s + 4),(h + 4)⟩
          have e6 : links l = y5 := by
            unfold links
            exact (ifR (noLe hs1) (ifL hs2 (ifR (noLe hs3) (ifR (noLe hs4) rfl))))
          have p7 : 1 ≤ (x + 1) :=
            (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
          have p8 : ((x + 1) + 1) ≤ (y + 2) :=
            (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p9 : ((y + 2) + 1) ≤ (z + 3) :=
            (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p10 : ((z + 3) + 1) ≤ (v + 4) :=
            (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs4) (Nat.add_le_add hyp.2.2.2.2.1 hs2)) 1 (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar q) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          have p11 : ((x + 1) + 1) ≤ (p + 1) :=
            (show ((x + 1) + 1) ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p12 : ((y + 2) + 1) ≤ (r + 3) :=
            (show ((y + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hs2 hyp.2.1)) 2 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar y) (right (left rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar z) (left (right rfl))) (right (left (left (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p13 : ((v + 4) + 1) ≤ (s + 4) :=
            (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p14 : (p + 1) ≤ (h + 4) :=
            (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1))) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
          have p15 : (r + 3) ≤ (h + 4) :=
            (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p16 : (q + 2) ≤ (h + 4) :=
            (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs3)) 1 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          have p17 : (s + 4) ≤ (h + 4) :=
            (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p18 : (p + 1) ≤ (y + 2) :=
            (show (p + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p19 : (p + 1) ≤ (z + 3) :=
            (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 (Nat.add_le_add hs1 bad0)) 1 (cat (atVar y) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p20 : (p + 1) ≤ (v + 4) :=
            (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs4) (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1)) 2 (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left (left rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          have p21 : ((z + 3) + 1) ≤ (r + 3) :=
            (show ((z + 3) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hs2)) 1 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p22 : ((q + 2) + 1) ≤ (r + 3) :=
            (show ((q + 2) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.1 bad0) 0 (cat (atVar q) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p23 : (r + 3) ≤ (v + 4) :=
            (show (r + 3) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs4 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p24 : (q + 2) ≤ (v + 4) :=
            (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs4 (Nat.add_le_add hyp.2.2.2.2.1 bad0)) 1 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          let v25 := ((x + 1) - 1)
          have h26 : ((1 + v25) = (x + 1)) := rejoin p7
          have p27 : 2 ≤ (y + 2) :=
            (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
          let v28 := ((y + 2) - 2)
          have h29 : ((2 + v28) = (y + 2)) := rejoin p27
          have p30 : 3 ≤ (z + 3) :=
            (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
          let v31 := ((z + 3) - 3)
          have h32 : ((3 + v31) = (z + 3)) := rejoin p30
          have p33 : 4 ≤ (v + 4) :=
            (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs4) (Nat.add_le_add hyp.2.2.2.2.1 (Nat.add_le_add hs2 (Nat.zero_le z)))) 1 (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar q) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atConst 4) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (right rfl)) (cat (atVar r) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar z) (left (right rfl))) (right (left (right rfl)))) (right (right (left (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          let v34 := ((v + 4) - 4)
          have h35 : ((4 + v34) = (v + 4)) := rejoin p33
          have p36 : 1 ≤ (p + 1) :=
            (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.2.1 (Nat.zero_le x))) 1 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (atVar p) (atVar x) (left (right rfl))) (right (right rfl))) (atConst 2) (left (left rfl))))))
          let v37 := ((p + 1) - 1)
          have h38 : ((1 + v37) = (p + 1)) := rejoin p36
          have p39 : 2 ≤ (q + 2) :=
            (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs2 (Nat.zero_le z))) 2 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 2) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
          let v40 := ((q + 2) - 2)
          have h41 : ((2 + v40) = (q + 2)) := rejoin p39
          have p42 : 3 ≤ (r + 3) :=
            (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hs2 (Nat.zero_le z))) 2 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (right rfl)))) (cat (cat (cat (atConst 3) (atVar r) (right rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar z) (left (right rfl))) (right (left (right rfl)))) (atConst 3) (left (left (left rfl)))))))
          let v43 := ((r + 3) - 3)
          have h44 : ((3 + v43) = (r + 3)) := rejoin p42
          have p45 : 4 ≤ (s + 4) :=
            (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le s)) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar s) (right rfl)) (atConst 1) (left rfl)))))
          let v46 := ((s + 4) - 4)
          have h47 : ((4 + v46) = (s + 4)) := rejoin p45
          have p48 : 4 ≤ (h + 4) :=
            (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
          let v49 := ((h + 4) - 4)
          have h50 : ((4 + v49) = (h + 4)) := rejoin p48
          let y51 : Box := ⟨v25,v28,v31,v34,v37,v40,v43,v46,v49⟩
          have e52 : coords y5 = y51 := by
            unfold coords
            exact (ifR (noLe hs1) (ifL p21 (ifR (noLe hs3) (ifR (noLe hs4) rfl))))
          have p53 : v25 ≤ x :=
            (show v25 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h26) bad0) 0 (cat (cat (atConst 1) (atVar v25) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v25) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p54 : x ≤ v25 :=
            (show x ≤ v25 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h26)) 0 (cat (cat (atVar v25) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v25) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p55 : v28 ≤ y :=
            (show v28 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h29) bad0) 0 (cat (cat (atConst 2) (atVar v28) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v28) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p56 : y ≤ v28 :=
            (show y ≤ v28 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h29)) 0 (cat (cat (atVar v28) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v28) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p57 : v31 ≤ z :=
            (show v31 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h32) bad0) 0 (cat (cat (atConst 3) (atVar v31) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v31) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p58 : z ≤ v31 :=
            (show z ≤ v31 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h32)) 0 (cat (cat (atVar v31) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v31) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p59 : v34 ≤ v :=
            (show v34 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h35) bad0) 0 (cat (cat (atConst 4) (atVar v34) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v34) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p60 : v ≤ v34 :=
            (show v ≤ v34 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h35)) 0 (cat (cat (atVar v34) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v34) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p61 : v37 ≤ p :=
            (show v37 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h38) bad0) 0 (cat (cat (atConst 1) (atVar v37) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v37) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p62 : p ≤ v37 :=
            (show p ≤ v37 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h38)) 0 (cat (cat (atVar v37) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v37) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p63 : v40 ≤ q :=
            (show v40 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h41) bad0) 0 (cat (cat (atConst 2) (atVar v40) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v40) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p64 : q ≤ v40 :=
            (show q ≤ v40 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h41)) 0 (cat (cat (atVar v40) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v40) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p65 : v43 ≤ r :=
            (show v43 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h44) bad0) 0 (cat (cat (atConst 3) (atVar v43) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v43) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p66 : r ≤ v43 :=
            (show r ≤ v43 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h44)) 0 (cat (cat (atVar v43) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v43) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p67 : v46 ≤ s :=
            (show v46 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h47) bad0) 0 (cat (cat (atConst 4) (atVar v46) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v46) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p68 : s ≤ v46 :=
            (show s ≤ v46 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h47)) 0 (cat (cat (atVar v46) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v46) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p69 : v49 ≤ h :=
            (show v49 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h50) bad0) 0 (cat (cat (atConst 4) (atVar v49) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v49) (left (right rfl))) (atConst 1) (left (left rfl))))))
          have p70 : h ≤ v49 :=
            (show h ≤ v49 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h50)) 0 (cat (cat (atVar v49) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v49) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
          let v71 := ((p + 1) - ((x + 1) + 1))
          have h72 : ((((x + 1) + 1) + v71) = (p + 1)) := rejoin p11
          let v73 := ((r + 3) - ((y + 2) + 1))
          have h74 : ((((y + 2) + 1) + v73) = (r + 3)) := rejoin p12
          let v75 := ((q + 2) - ((z + 3) + 1))
          have h76 : ((((z + 3) + 1) + v75) = (q + 2)) := rejoin hs2
          let v77 := ((s + 4) - ((v + 4) + 1))
          have h78 : ((((v + 4) + 1) + v77) = (s + 4)) := rejoin p13
          let v79 := (p - (x + 1))
          have h80 : (((x + 1) + v79) = p) := rejoin hyp.2.2.2.2.2.2.2.1
          let v81 := (q - (y + 1))
          have h82 : (((y + 1) + v81) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
          let v83 := (r - (z + 1))
          have h84 : (((z + 1) + v83) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
          let v85 := (s - (v + 1))
          have h86 : (((v + 1) + v85) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
          have p87 : (((v71 + v73) + v75) + v77) ≤ (((v79 + v81) + v83) + v85) :=
            (show (((v71 + v73) + v75) + v77) ≤ (((v79 + v81) + v83) + v85) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h82) (eqR h84)) (Nat.add_le_add (eqR h86) (eqL h78))) (Nat.add_le_add (Nat.add_le_add (eqL h76) (eqL h74)) (Nat.add_le_add (eqL h72) (Nat.add_le_add bad0 (eqR h80))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v71) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v79) (atVar v81) (left (right rfl))) (atVar v83) (left (left (right rfl)))) (atVar v85) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v85) (left (right rfl))) (cat (atVar s) (atConst 4) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar v71) (atVar v73) (left (right rfl))) (atVar v75) (left (left (right rfl)))) (atVar v77) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          have p88 : (((v79 + v81) + v83) + v85) ≤ (((v71 + v73) + v75) + v77) :=
            (show (((v79 + v81) + v83) + v85) ≤ (((v71 + v73) + v75) + v77) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h76) (eqR h74)) (Nat.add_le_add (eqR h78) (eqL h86))) (Nat.add_le_add (Nat.add_le_add (eqL h84) (eqL h82)) (Nat.add_le_add (eqL h80) (Nat.add_le_add bad0 (eqR h72))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v85) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v83) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v81) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v79) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v71) (atVar v73) (left (right rfl))) (atVar v75) (left (left (right rfl)))) (atVar v77) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atVar p) (atConst 1) (left rfl)) (right (left (left (left (left rfl)))))) (right (right (right (right (right (left (left rfl)))))))) (right (right (right (right (right (right (left (left (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (right (right (right (right (left (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v75) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v73) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v77) (left (right rfl))) (atVar s) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (cat (atVar v79) (atVar v81) (left (right rfl))) (atVar v83) (left (left (right rfl)))) (atVar v85) (left (left (left (right rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v71) (right (left rfl))) (right (left (left (left (left (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (left (left (left (right (right (right (right (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
          rw [e6,e52]
          exact ⟨⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨hs2, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨p17, ⟨(Or.inl p18), ⟨(Or.inl p19), ⟨(Or.inl p20), ⟨(Or.inr p22), ⟨(Or.inl p23), (Or.inl p24)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
              (extBox (Nat.le_antisymm p53 p54) (Nat.le_antisymm p55 p56) (Nat.le_antisymm p57 p58) (Nat.le_antisymm p59 p60) (Nat.le_antisymm p61 p62) (Nat.le_antisymm p63 p64) (Nat.le_antisymm p65 p66) (Nat.le_antisymm p67 p68) (Nat.le_antisymm p69 p70)),
              rfl,
              (Nat.le_antisymm p87 p88)⟩
    · intro hs2
      refine altLe ((v + 4) + 1) (r + 3) ?_ ?_
      · intro hs3
        let y4 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(p + 1),(q + 2),(s + 4),(r + 3),(h + 4)⟩
        have e5 : links l = y4 := by
          unfold links
          exact (ifR (noLe hs1) (ifR (noLe hs2) (ifL hs3 rfl)))
        have p6 : 1 ≤ (x + 1) :=
          (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
        have p7 : ((x + 1) + 1) ≤ (y + 2) :=
          (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p8 : ((y + 2) + 1) ≤ (z + 3) :=
          (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p9 : ((z + 3) + 1) ≤ (v + 4) :=
          (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p10 : ((x + 1) + 1) ≤ (p + 1) :=
          (show ((x + 1) + 1) ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p11 : ((y + 2) + 1) ≤ (q + 2) :=
          (show ((y + 2) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p12 : ((z + 3) + 1) ≤ (s + 4) :=
          (show ((z + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hs3 hyp.2.2.1)) 2 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (left (right (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p13 : (p + 1) ≤ (h + 4) :=
          (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) (Nat.add_le_add (Nat.add_le_add hs3 hyp.2.2.1) (Nat.add_le_add hs2 hyp.2.2.2.1))) 4 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (right (right (left (left rfl))))) (left (right (right (left (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (right (left (left (right rfl))))) (left (left (right (right (left (right (right rfl)))))))) (atConst 5) (left (left (left (left (left (left (left rfl)))))))))))
        have p14 : (q + 2) ≤ (h + 4) :=
          (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p15 : (s + 4) ≤ (h + 4) :=
          (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p16 : (r + 3) ≤ (h + 4) :=
          (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 1 (cat (atVar r) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar s) (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar h) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p17 : (p + 1) ≤ (y + 2) :=
          (show (p + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p18 : (p + 1) ≤ (z + 3) :=
          (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add hyp.2.2.2.1 bad0)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p19 : (p + 1) ≤ (v + 4) :=
          (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hs2 hyp.2.2.2.1) (Nat.add_le_add bad0 hyp.2.2.1)) 2 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (left (right (right rfl))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v) (left (right rfl))) (right (left (right (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p20 : (q + 2) ≤ (z + 3) :=
          (show (q + 2) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p21 : (q + 2) ≤ (v + 4) :=
          (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add bad0 hyp.2.2.1)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v) (left (right rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p22 : ((v + 4) + 1) ≤ (s + 4) :=
          (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.1 hs3)) 1 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p23 : ((r + 3) + 1) ≤ (s + 4) :=
          (show ((r + 3) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.1 bad0) 0 (cat (atVar r) (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar s) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        let v24 := ((x + 1) - 1)
        have h25 : ((1 + v24) = (x + 1)) := rejoin p6
        have p26 : 2 ≤ (y + 2) :=
          (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
        let v27 := ((y + 2) - 2)
        have h28 : ((2 + v27) = (y + 2)) := rejoin p26
        have p29 : 3 ≤ (z + 3) :=
          (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
        let v30 := ((z + 3) - 3)
        have h31 : ((3 + v30) = (z + 3)) := rejoin p29
        have p32 : 4 ≤ (v + 4) :=
          (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
        let v33 := ((v + 4) - 4)
        have h34 : ((4 + v33) = (v + 4)) := rejoin p32
        have p35 : 1 ≤ (p + 1) :=
          (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.2.1 (Nat.zero_le x))) 1 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (atVar p) (atVar x) (left (right rfl))) (right (right rfl))) (atConst 2) (left (left rfl))))))
        let v36 := ((p + 1) - 1)
        have h37 : ((1 + v36) = (p + 1)) := rejoin p35
        have p38 : 2 ≤ (q + 2) :=
          (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.1 (Nat.zero_le y))) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar y) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 2) (cat (atVar q) (atVar y) (left (right rfl))) (right (right rfl))) (atConst 2) (left (left rfl))))))
        let v39 := ((q + 2) - 2)
        have h40 : ((2 + v39) = (q + 2)) := rejoin p38
        have p41 : 3 ≤ (r + 3) :=
          (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs3 (Nat.zero_le v))) 2 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 3) (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right rfl))) (atConst 3) (left (left rfl))))))
        let v42 := ((r + 3) - 3)
        have h43 : ((3 + v42) = (r + 3)) := rejoin p41
        have p44 : 4 ≤ (s + 4) :=
          (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.1) (Nat.add_le_add hs3 (Nat.zero_le v))) 2 (cat (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (left (right rfl)))) (cat (cat (cat (atConst 4) (atVar s) (right rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (left (right rfl)))) (atConst 3) (left (left (left rfl)))))))
        let v45 := ((s + 4) - 4)
        have h46 : ((4 + v45) = (s + 4)) := rejoin p44
        have p47 : 4 ≤ (h + 4) :=
          (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
        let v48 := ((h + 4) - 4)
        have h49 : ((4 + v48) = (h + 4)) := rejoin p47
        let y50 : Box := ⟨v24,v27,v30,v33,v36,v39,v42,v45,v48⟩
        have e51 : coords y4 = y50 := by
          unfold coords
          exact (ifR (noLe hs1) (ifR (noLe hs2) (ifL p22 rfl)))
        have p52 : v24 ≤ x :=
          (show v24 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h25) bad0) 0 (cat (cat (atConst 1) (atVar v24) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v24) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p53 : x ≤ v24 :=
          (show x ≤ v24 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h25)) 0 (cat (cat (atVar v24) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v24) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p54 : v27 ≤ y :=
          (show v27 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h28) bad0) 0 (cat (cat (atConst 2) (atVar v27) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v27) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p55 : y ≤ v27 :=
          (show y ≤ v27 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h28)) 0 (cat (cat (atVar v27) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v27) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p56 : v30 ≤ z :=
          (show v30 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h31) bad0) 0 (cat (cat (atConst 3) (atVar v30) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v30) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p57 : z ≤ v30 :=
          (show z ≤ v30 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h31)) 0 (cat (cat (atVar v30) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v30) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p58 : v33 ≤ v :=
          (show v33 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h34) bad0) 0 (cat (cat (atConst 4) (atVar v33) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v33) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p59 : v ≤ v33 :=
          (show v ≤ v33 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h34)) 0 (cat (cat (atVar v33) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v33) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p60 : v36 ≤ p :=
          (show v36 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h37) bad0) 0 (cat (cat (atConst 1) (atVar v36) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v36) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p61 : p ≤ v36 :=
          (show p ≤ v36 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h37)) 0 (cat (cat (atVar v36) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v36) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p62 : v39 ≤ q :=
          (show v39 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h40) bad0) 0 (cat (cat (atConst 2) (atVar v39) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v39) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p63 : q ≤ v39 :=
          (show q ≤ v39 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h40)) 0 (cat (cat (atVar v39) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v39) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p64 : v42 ≤ r :=
          (show v42 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h43) bad0) 0 (cat (cat (atConst 3) (atVar v42) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v42) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p65 : r ≤ v42 :=
          (show r ≤ v42 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h43)) 0 (cat (cat (atVar v42) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v42) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p66 : v45 ≤ s :=
          (show v45 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h46) bad0) 0 (cat (cat (atConst 4) (atVar v45) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v45) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p67 : s ≤ v45 :=
          (show s ≤ v45 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h46)) 0 (cat (cat (atVar v45) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v45) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p68 : v48 ≤ h :=
          (show v48 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h49) bad0) 0 (cat (cat (atConst 4) (atVar v48) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v48) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p69 : h ≤ v48 :=
          (show h ≤ v48 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h49)) 0 (cat (cat (atVar v48) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v48) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        let v70 := ((p + 1) - ((x + 1) + 1))
        have h71 : ((((x + 1) + 1) + v70) = (p + 1)) := rejoin p10
        let v72 := ((q + 2) - ((y + 2) + 1))
        have h73 : ((((y + 2) + 1) + v72) = (q + 2)) := rejoin p11
        let v74 := ((s + 4) - ((z + 3) + 1))
        have h75 : ((((z + 3) + 1) + v74) = (s + 4)) := rejoin p12
        let v76 := ((r + 3) - ((v + 4) + 1))
        have h77 : ((((v + 4) + 1) + v76) = (r + 3)) := rejoin hs3
        let v78 := (p - (x + 1))
        have h79 : (((x + 1) + v78) = p) := rejoin hyp.2.2.2.2.2.2.2.1
        let v80 := (q - (y + 1))
        have h81 : (((y + 1) + v80) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
        let v82 := (r - (z + 1))
        have h83 : (((z + 1) + v82) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
        let v84 := (s - (v + 1))
        have h85 : (((v + 1) + v84) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
        have p86 : (((v70 + v72) + v74) + v76) ≤ (((v78 + v80) + v82) + v84) :=
          (show (((v70 + v72) + v74) + v76) ≤ (((v78 + v80) + v82) + v84) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h81) (eqR h83)) (Nat.add_le_add (eqR h85) (eqL h77))) (Nat.add_le_add (Nat.add_le_add (eqL h75) (eqL h73)) (Nat.add_le_add (eqL h71) (Nat.add_le_add bad0 (eqR h79))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v70) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v78) (atVar v80) (left (right rfl))) (atVar v82) (left (left (right rfl)))) (atVar v84) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v84) (left (right rfl))) (cat (atVar r) (atConst 3) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar v70) (atVar v72) (left (right rfl))) (atVar v74) (left (left (right rfl)))) (atVar v76) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (right (left (right (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
        have p87 : (((v78 + v80) + v82) + v84) ≤ (((v70 + v72) + v74) + v76) :=
          (show (((v78 + v80) + v82) + v84) ≤ (((v70 + v72) + v74) + v76) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h73) (eqR h77)) (Nat.add_le_add (eqR h75) (eqL h85))) (Nat.add_le_add (Nat.add_le_add (eqL h83) (eqL h81)) (Nat.add_le_add (eqL h79) (Nat.add_le_add bad0 (eqR h71))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v84) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v70) (atVar v72) (left (right rfl))) (atVar v74) (left (left (right rfl)))) (atVar v76) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atVar p) (atConst 1) (left rfl)) (right (left (left (left (left rfl)))))) (right (right (right (right (right (left (left rfl)))))))) (right (right (right (right (right (right (left (left (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (right (right (right (right (left (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (atVar s) (right (left (left rfl)))) (right (left (left (right (left (left (right rfl)))))))) (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (cat (atVar v78) (atVar v80) (left (right rfl))) (atVar v82) (left (left (right rfl)))) (atVar v84) (left (left (left (right rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v70) (right (left rfl))) (right (left (left (left (left (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (left (left (left (right (right (right (right (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
        rw [e5,e51]
        exact ⟨⟨p6, ⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨hs3, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨(Or.inl p17), ⟨(Or.inl p18), ⟨(Or.inl p19), ⟨(Or.inl p20), ⟨(Or.inl p21), (Or.inr p23)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
            (extBox (Nat.le_antisymm p52 p53) (Nat.le_antisymm p54 p55) (Nat.le_antisymm p56 p57) (Nat.le_antisymm p58 p59) (Nat.le_antisymm p60 p61) (Nat.le_antisymm p62 p63) (Nat.le_antisymm p64 p65) (Nat.le_antisymm p66 p67) (Nat.le_antisymm p68 p69)),
            rfl,
            (Nat.le_antisymm p86 p87)⟩
      · intro hs3
        let y4 : Arcs := ⟨(x + 1),(y + 2),(z + 3),(v + 4),(p + 1),(q + 2),(r + 3),(s + 4),(h + 4)⟩
        have e5 : links l = y4 := by
          unfold links
          exact (ifR (noLe hs1) (ifR (noLe hs2) (ifR (noLe hs3) rfl)))
        have p6 : 1 ≤ (x + 1) :=
          (show 1 ≤ (x + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le x)) 0 (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 1) (atVar x) (right rfl)) (atConst 1) (left rfl)))))
        have p7 : ((x + 1) + 1) ≤ (y + 2) :=
          (show ((x + 1) + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.1 bad0) 0 (cat (atVar x) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p8 : ((y + 2) + 1) ≤ (z + 3) :=
          (show ((y + 2) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 bad0) 0 (cat (atVar y) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p9 : ((z + 3) + 1) ≤ (v + 4) :=
          (show ((z + 3) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.1) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar z) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p10 : ((x + 1) + 1) ≤ (p + 1) :=
          (show ((x + 1) + 1) ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p11 : ((y + 2) + 1) ≤ (q + 2) :=
          (show ((y + 2) + 1) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p12 : ((z + 3) + 1) ≤ (r + 3) :=
          (show ((z + 3) + 1) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p13 : ((v + 4) + 1) ≤ (s + 4) :=
          (show ((v + 4) + 1) ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p14 : (p + 1) ≤ (h + 4) :=
          (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1))) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 4) (left (left (left (left (left rfl)))))))))
        have p15 : (q + 2) ≤ (h + 4) :=
          (show (q + 2) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p16 : (r + 3) ≤ (h + 4) :=
          (show (r + 3) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 1 (cat (atVar r) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar s) (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar h) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p17 : (s + 4) ≤ (h + 4) :=
          (show (s + 4) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p18 : (p + 1) ≤ (y + 2) :=
          (show (p + 1) ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p19 : (p + 1) ≤ (z + 3) :=
          (show (p + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 (Nat.add_le_add hyp.2.2.2.1 bad0)) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p20 : (p + 1) ≤ (v + 4) :=
          (show (p + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hs3) (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1)) 2 (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left (left rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (atConst 3) (left (left (left (left rfl))))))))
        have p21 : (q + 2) ≤ (z + 3) :=
          (show (q + 2) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p22 : (q + 2) ≤ (v + 4) :=
          (show (q + 2) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs3 (Nat.add_le_add hyp.2.2.2.2.1 bad0)) 1 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
        have p23 : (r + 3) ≤ (v + 4) :=
          (show (r + 3) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        let v24 := ((x + 1) - 1)
        have h25 : ((1 + v24) = (x + 1)) := rejoin p6
        have p26 : 2 ≤ (y + 2) :=
          (show 2 ≤ (y + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le y)) 0 (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 2) (atVar y) (right rfl)) (atConst 1) (left rfl)))))
        let v27 := ((y + 2) - 2)
        have h28 : ((2 + v27) = (y + 2)) := rejoin p26
        have p29 : 3 ≤ (z + 3) :=
          (show 3 ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le z)) 0 (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 3) (atVar z) (right rfl)) (atConst 1) (left rfl)))))
        let v30 := ((z + 3) - 3)
        have h31 : ((3 + v30) = (z + 3)) := rejoin p29
        have p32 : 4 ≤ (v + 4) :=
          (show 4 ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le v)) 0 (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar v) (right rfl)) (atConst 1) (left rfl)))))
        let v33 := ((v + 4) - 4)
        have h34 : ((4 + v33) = (v + 4)) := rejoin p32
        have p35 : 1 ≤ (p + 1) :=
          (show 1 ≤ (p + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.2.1 (Nat.zero_le x))) 1 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 1) (cat (atVar p) (atVar x) (left (right rfl))) (right (right rfl))) (atConst 2) (left (left rfl))))))
        let v36 := ((p + 1) - 1)
        have h37 : ((1 + v36) = (p + 1)) := rejoin p35
        have p38 : 2 ≤ (q + 2) :=
          (show 2 ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.1 (Nat.zero_le y))) 1 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar y) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 2) (cat (atVar q) (atVar y) (left (right rfl))) (right (right rfl))) (atConst 2) (left (left rfl))))))
        let v39 := ((q + 2) - 2)
        have h40 : ((2 + v39) = (q + 2)) := rejoin p38
        have p41 : 3 ≤ (r + 3) :=
          (show 3 ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.1 (Nat.zero_le z))) 1 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 3) (cat (atVar r) (atVar z) (left (right rfl))) (right (right rfl))) (atConst 2) (left (left rfl))))))
        let v42 := ((r + 3) - 3)
        have h43 : ((3 + v42) = (r + 3)) := rejoin p41
        have p44 : 4 ≤ (s + 4) :=
          (show 4 ≤ (s + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 (Nat.zero_le v))) 1 (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atConst 4) (cat (atVar s) (atVar v) (left (right rfl))) (right (right rfl))) (atConst 2) (left (left rfl))))))
        let v45 := ((s + 4) - 4)
        have h46 : ((4 + v45) = (s + 4)) := rejoin p44
        have p47 : 4 ≤ (h + 4) :=
          (show 4 ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.zero_le h)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atConst 0) (left rfl)) (cat (cat (atConst 4) (atVar h) (right rfl)) (atConst 1) (left rfl)))))
        let v48 := ((h + 4) - 4)
        have h49 : ((4 + v48) = (h + 4)) := rejoin p47
        let y50 : Box := ⟨v24,v27,v30,v33,v36,v39,v42,v45,v48⟩
        have e51 : coords y4 = y50 := by
          unfold coords
          exact (ifR (noLe hs1) (ifR (noLe hs2) (ifR (noLe hs3) rfl)))
        have p52 : v24 ≤ x :=
          (show v24 ≤ x from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h25) bad0) 0 (cat (cat (atConst 1) (atVar v24) (right rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v24) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p53 : x ≤ v24 :=
          (show x ≤ v24 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h25)) 0 (cat (cat (atVar v24) (atConst 1) (left rfl)) (cat (atVar x) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (atVar x) (cat (atConst 1) (atVar v24) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p54 : v27 ≤ y :=
          (show v27 ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h28) bad0) 0 (cat (cat (atConst 2) (atVar v27) (right rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar v27) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p55 : y ≤ v27 :=
          (show y ≤ v27 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h28)) 0 (cat (cat (atVar v27) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (atVar y) (cat (atConst 2) (atVar v27) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p56 : v30 ≤ z :=
          (show v30 ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h31) bad0) 0 (cat (cat (atConst 3) (atVar v30) (right rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar v30) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p57 : z ≤ v30 :=
          (show z ≤ v30 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h31)) 0 (cat (cat (atVar v30) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar z) (cat (atConst 3) (atVar v30) (right rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p58 : v33 ≤ v :=
          (show v33 ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h34) bad0) 0 (cat (cat (atConst 4) (atVar v33) (right rfl)) (cat (atVar v) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar v33) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p59 : v ≤ v33 :=
          (show v ≤ v33 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h34)) 0 (cat (cat (atVar v33) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (cat (atConst 4) (atVar v33) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p60 : v36 ≤ p :=
          (show v36 ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h37) bad0) 0 (cat (cat (atConst 1) (atVar v36) (right rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v36) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p61 : p ≤ v36 :=
          (show p ≤ v36 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h37)) 0 (cat (cat (atVar v36) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (cat (atConst 1) (atVar v36) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p62 : v39 ≤ q :=
          (show v39 ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h40) bad0) 0 (cat (cat (atConst 2) (atVar v39) (right rfl)) (cat (atVar q) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atVar v39) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p63 : q ≤ v39 :=
          (show q ≤ v39 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h40)) 0 (cat (cat (atVar v39) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar q) (cat (atConst 2) (atVar v39) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p64 : v42 ≤ r :=
          (show v42 ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h43) bad0) 0 (cat (cat (atConst 3) (atVar v42) (right rfl)) (cat (atVar r) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atVar v42) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p65 : r ≤ v42 :=
          (show r ≤ v42 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h43)) 0 (cat (cat (atVar v42) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (cat (cat (atVar r) (cat (atConst 3) (atVar v42) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p66 : v45 ≤ s :=
          (show v45 ≤ s from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h46) bad0) 0 (cat (cat (atConst 4) (atVar v45) (right rfl)) (cat (atVar s) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar s) (atConst 4) (left rfl)) (atVar v45) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p67 : s ≤ v45 :=
          (show s ≤ v45 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h46)) 0 (cat (cat (atVar v45) (atConst 1) (left rfl)) (cat (atVar s) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar s) (cat (atConst 4) (atVar v45) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p68 : v48 ≤ h :=
          (show v48 ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h49) bad0) 0 (cat (cat (atConst 4) (atVar v48) (right rfl)) (cat (atVar h) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v48) (left (right rfl))) (atConst 1) (left (left rfl))))))
        have p69 : h ≤ v48 :=
          (show h ≤ v48 from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (eqR h49)) 0 (cat (cat (atVar v48) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (atConst 4) (atVar v48) (right rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
        let v70 := ((p + 1) - ((x + 1) + 1))
        have h71 : ((((x + 1) + 1) + v70) = (p + 1)) := rejoin p10
        let v72 := ((q + 2) - ((y + 2) + 1))
        have h73 : ((((y + 2) + 1) + v72) = (q + 2)) := rejoin p11
        let v74 := ((r + 3) - ((z + 3) + 1))
        have h75 : ((((z + 3) + 1) + v74) = (r + 3)) := rejoin p12
        let v76 := ((s + 4) - ((v + 4) + 1))
        have h77 : ((((v + 4) + 1) + v76) = (s + 4)) := rejoin p13
        let v78 := (p - (x + 1))
        have h79 : (((x + 1) + v78) = p) := rejoin hyp.2.2.2.2.2.2.2.1
        let v80 := (q - (y + 1))
        have h81 : (((y + 1) + v80) = q) := rejoin hyp.2.2.2.2.2.2.2.2.1
        let v82 := (r - (z + 1))
        have h83 : (((z + 1) + v82) = r) := rejoin hyp.2.2.2.2.2.2.2.2.2.1
        let v84 := (s - (v + 1))
        have h85 : (((v + 1) + v84) = s) := rejoin hyp.2.2.2.2.2.2.2.2.2.2
        have p86 : (((v70 + v72) + v74) + v76) ≤ (((v78 + v80) + v82) + v84) :=
          (show (((v70 + v72) + v74) + v76) ≤ (((v78 + v80) + v82) + v84) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h81) (eqR h83)) (Nat.add_le_add (eqR h85) (eqL h77))) (Nat.add_le_add (Nat.add_le_add (eqL h75) (eqL h73)) (Nat.add_le_add (eqL h71) (Nat.add_le_add bad0 (eqR h79))))) 0 (cat (cat (cat (atVar q) (atVar r) (left (right rfl))) (cat (atVar s) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v70) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v78) (atVar v80) (left (right rfl))) (atVar v82) (left (left (right rfl)))) (atVar v84) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (atVar p) (right (left (left (left (left rfl)))))) (right (left (right (right (right (right (left rfl)))))))) (right (right (left (left (right (right (right (right (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (left (right (right (right (right (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v84) (left (right rfl))) (cat (atVar s) (atConst 4) (left rfl)) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar v70) (atVar v72) (left (right rfl))) (atVar v74) (left (left (right rfl)))) (atVar v76) (left (left (left (right rfl))))) (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (left (left (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (right (right (right (right (left (left (left (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
        have p87 : (((v78 + v80) + v82) + v84) ≤ (((v70 + v72) + v74) + v76) :=
          (show (((v78 + v80) + v82) + v84) ≤ (((v70 + v72) + v74) + v76) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h73) (eqR h75)) (Nat.add_le_add (eqR h77) (eqL h85))) (Nat.add_le_add (Nat.add_le_add (eqL h83) (eqL h81)) (Nat.add_le_add (eqL h79) (Nat.add_le_add bad0 (eqR h71))))) 0 (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (atVar s) (atConst 4) (left rfl)) (cat (cat (atVar v) (atConst 1) (left rfl)) (atVar v84) (left (right rfl))) (left (right (right rfl)))) (left (left (right (right (right rfl)))))) (cat (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (atVar v82) (right (left rfl))) (cat (cat (atVar y) (atConst 1) (left rfl)) (atVar v80) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atVar v78) (right (left rfl))) (cat (cat (cat (cat (cat (atVar v70) (atVar v72) (left (right rfl))) (atVar v74) (left (left (right rfl)))) (atVar v76) (left (left (left (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (cat (atVar p) (atConst 1) (left rfl)) (right (left (left (left (left rfl)))))) (right (right (right (right (right (left (left rfl)))))))) (right (right (right (right (right (right (left (left (right (left (left rfl)))))))))))) (right (left (left (left (left (right (right (right (right (right (right (right (left (right (right (right rfl))))))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v72) (right (left rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v74) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar v76) (left (right rfl))) (atVar s) (right (left (left rfl)))) (right (right (left (left (right (left (left rfl)))))))) (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (cat (atVar v78) (atVar v80) (left (right rfl))) (atVar v82) (left (left (right rfl)))) (atVar v84) (left (left (left (right rfl))))) (cat (cat (cat (atVar x) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v70) (right (left rfl))) (right (left (left (left (left (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (right (left (left (right (right (right (right (right (right rfl)))))))))) (right (right (right (left (left (right (left (left (left (right (right (right (right (right (left (left rfl))))))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))))))))
        rw [e5,e51]
        exact ⟨⟨p6, ⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨p13, ⟨p14, ⟨p15, ⟨p16, ⟨p17, ⟨(Or.inl p18), ⟨(Or.inl p19), ⟨(Or.inl p20), ⟨(Or.inl p21), ⟨(Or.inl p22), (Or.inl p23)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
            (extBox (Nat.le_antisymm p52 p53) (Nat.le_antisymm p54 p55) (Nat.le_antisymm p56 p57) (Nat.le_antisymm p58 p59) (Nat.le_antisymm p60 p61) (Nat.le_antisymm p62 p63) (Nat.le_antisymm p64 p65) (Nat.le_antisymm p66 p67) (Nat.le_antisymm p68 p69)),
            rfl,
            (Nat.le_antisymm p86 p87)⟩

#print axioms makeArcs

end WidthFive
