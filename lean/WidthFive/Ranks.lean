import WidthFive.Domains
namespace WidthFive
open Cert
set_option maxHeartbeats 200000000
set_option maxRecDepth 32768
set_option linter.unusedVariables false

def maxAt (l : Box) (t : Nat) :=
  if l.v+4 ≤ t+3 then t+4 else if l.z+3 ≤ t+2 then t+3
  else if l.y+2 ≤ t+1 then t+2 else if l.x+1 ≤ t then t+1 else t
def endP (l : Box) := maxAt l l.p
def endQ (l : Box) := maxAt l l.q
def endR (l : Box) := maxAt l l.r
def endS (l : Box) := maxAt l l.s

def ranked (l : Box) : Nat :=
  let t1 := endP l
  let t2 := endQ l
  let t3 := endR l
  let t4 := endS l
  (l.h+4-t1) +
    (if t1 < l.y+2 then (l.h+4-t2) +
      (if t2 < l.z+3 then (l.h+4-t3) + (if t3 < l.v+4 then l.h+4-t4 else 0)
       else if t2 < l.v+4 then l.h+4-t4 else 0)
    else if t1 < l.z+3 then (l.h+4-t3) + (if t3 < l.v+4 then l.h+4-t4 else 0)
    else if t1 < l.v+4 then l.h+4-t4 else 0)

theorem ranking (l : Box) (hyp : Good l) :
    ranked l = mingarc l := by
  let x := l.x
  let y := l.y
  let z := l.z
  let v := l.v
  let p := l.p
  let q := l.q
  let r := l.r
  let s := l.s
  let h := l.h
  refine altLe (v + 4) (p + 3) ?_ ?_
  · intro hs1
    let y2 : Nat := ((p + 3) + 1)
    have e3 : endP l = y2 := by
      unfold endP maxAt
      exact (ifL hs1 rfl)
    have p4 : (v + 4) ≤ (q + 3) :=
      (show (v + 4) ≤ (q + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.1 hs1)) 0 (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 3) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
    let y5 : Nat := ((q + 3) + 1)
    have e6 : endQ l = y5 := by
      unfold endQ maxAt
      exact (ifL p4 rfl)
    have p7 : (v + 4) ≤ (r + 3) :=
      (show (v + 4) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 hs1)) 0 (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar q) (right (left rfl))) (cat (atVar p) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar r) (right (left rfl))) (cat (atVar q) (cat (atVar p) (atConst 3) (left rfl)) (right (left rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    let y8 : Nat := ((r + 3) + 1)
    have e9 : endR l = y8 := by
      unfold endR maxAt
      exact (ifL p7 rfl)
    have p10 : (v + 4) ≤ (s + 3) :=
      (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
    let y11 : Nat := ((s + 3) + 1)
    have e12 : endS l = y11 := by
      unfold endS maxAt
      exact (ifL p10 rfl)
    have p13 : ((p + 3) + 1) ≤ (h + 4) :=
      (show ((p + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.1 (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1))) 0 (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (atVar p) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (right rfl)))) (right (right (left (left (right rfl)))))) (cat (cat (cat (atVar s) (atVar r) (right (left rfl))) (cat (atVar q) (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (right (right (left rfl)))) (right (right (right (left (left rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
    let v14 := ((h + 4) - ((p + 3) + 1))
    have h15 : ((((p + 3) + 1) + v14) = (h + 4)) := rejoin p13
    have p16 : ((y + 2) + 1) ≤ (((p + 3) + 1) + 1) :=
      (show ((y + 2) + 1) ≤ (((p + 3) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.1 bad0) (Nat.add_le_add hs1 hyp.2.2.1)) 3 (cat (cat (atVar y) (cat (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar z) (left (right rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar z) (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right (left (left rfl))))) (atConst 4) (left (left (left (left rfl))))))))
    have p17 : ((z + 3) + 1) ≤ (((p + 3) + 1) + 1) :=
      (show ((z + 3) + 1) ≤ (((p + 3) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs1 hyp.2.2.1)) 2 (cat (cat (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right (left rfl)))) (atConst 3) (left (left (left rfl)))))))
    have p18 : ((v + 4) + 1) ≤ (((p + 3) + 1) + 1) :=
      (show ((v + 4) + 1) ≤ (((p + 3) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs1) 1 (cat (cat (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 3) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
    have p19 : (y + 1) ≤ p :=
      (show (y + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.1 bad0) (Nat.add_le_add hs1 hyp.2.2.1)) 0 (cat (cat (atVar y) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar z) (left (right rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar z) (cat (atVar y) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar p) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    have p20 : (z + 1) ≤ p :=
      (show (z + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs1 hyp.2.2.1)) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
    have p21 : (v + 1) ≤ p :=
      (show (v + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs1) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (atVar p) (atConst 3) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
    have p22 : p ≤ h :=
      (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (eqL h15) (Nat.zero_le v14))) 0 (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v14) (left (right rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar p) (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v14) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
    let v23 := (h - p)
    have h24 : ((p + v23) = h) := rejoin p22
    let y25 : Nat := v23
    have e26 : mingarc l = y25 := by
      unfold mingarc
      exact (ifR (noLe p19) (ifR (noLe p20) (ifR (noLe p21) rfl)))
    have p27 : (v14 + 0) ≤ v23 :=
      (show (v14 + 0) ≤ v23 from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h15) (Nat.add_le_add bad0 (eqR h24))) 0 (cat (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v14) (left (right rfl))) (cat (cat (atVar v23) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar v14) (atConst 0) (left rfl)) (cat (atVar p) (atVar v23) (left (right rfl))) (right (left (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    have p28 : v23 ≤ (v14 + 0) :=
      (show v23 ≤ (v14 + 0) from contra (fun bad0 => (oppose (Nat.add_le_add (eqL h24) (Nat.add_le_add bad0 (eqR h15))) 0 (cat (cat (atVar p) (atVar v23) (left (right rfl))) (cat (cat (cat (atVar v14) (atConst 0) (left rfl)) (atConst 1) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (right (left (right (left rfl))))) (cat (cat (atVar h) (cat (atVar v23) (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v14) (left (right rfl))) (right (right (left rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
    dsimp only [ranked]
    rw [e3,e6,e9,e12,e26]
    exact Eq.trans (show _ = (v14 + 0) from (addEq rfl (ifR (noLe p16) (ifR (noLe p17) (ifR (noLe p18) rfl))))) (Nat.le_antisymm p27 p28)
  · intro hs1
    refine altLe (z + 3) (p + 2) ?_ ?_
    · intro hs2
      let y3 : Nat := ((p + 2) + 1)
      have e4 : endP l = y3 := by
        unfold endP maxAt
        exact (ifR (noLe hs1) (ifL hs2 rfl))
      refine altLe (v + 4) (q + 3) ?_ ?_
      · intro hs5
        let y6 : Nat := ((q + 3) + 1)
        have e7 : endQ l = y6 := by
          unfold endQ maxAt
          exact (ifL hs5 rfl)
        have p8 : (v + 4) ≤ (r + 3) :=
          (show (v + 4) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hs5)) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 3) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        let y9 : Nat := ((r + 3) + 1)
        have e10 : endR l = y9 := by
          unfold endR maxAt
          exact (ifL p8 rfl)
        have p11 : (v + 4) ≤ (s + 3) :=
          (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
        let y12 : Nat := ((s + 3) + 1)
        have e13 : endS l = y12 := by
          unfold endS maxAt
          exact (ifL p11 rfl)
        have p14 : ((p + 2) + 1) ≤ (h + 4) :=
          (show ((p + 2) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1))) 1 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 2) (left (left (left (left (left rfl)))))))))
        let v15 := ((h + 4) - ((p + 2) + 1))
        have h16 : ((((p + 2) + 1) + v15) = (h + 4)) := rejoin p14
        have p17 : ((y + 2) + 1) ≤ (((p + 2) + 1) + 1) :=
          (show ((y + 2) + 1) ≤ (((p + 2) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 (Nat.add_le_add bad0 hs2)) 2 (cat (atVar y) (cat (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 3) (left (left (left rfl)))))))
        have p18 : ((z + 3) + 1) ≤ (((p + 2) + 1) + 1) :=
          (show ((z + 3) + 1) ≤ (((p + 2) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs2) 1 (cat (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
        have p19 : (((p + 2) + 1) + 1) ≤ (v + 4) :=
          (show (((p + 2) + 1) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p20 : ((s + 3) + 1) ≤ (h + 4) :=
          (show ((s + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
        let v21 := ((h + 4) - ((s + 3) + 1))
        have h22 : ((((s + 3) + 1) + v21) = (h + 4)) := rejoin p20
        have p23 : (y + 1) ≤ p :=
          (show (y + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 (Nat.add_le_add bad0 hs2)) 0 (cat (atVar y) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        have p24 : (z + 1) ≤ p :=
          (show (z + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs2) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p25 : p ≤ v :=
          (show p ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
        have p26 : p ≤ h :=
          (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 (Nat.add_le_add hyp.2.2.2.2.1 hyp.2.2.2.1))) 0 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (cat (atVar q) (atVar p) (right (left rfl))) (right (right (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar r) (atVar q) (right (left rfl))) (right (right (left rfl)))) (left (left (right (right (right rfl)))))) (atConst 1) (left (left (left (left (left rfl)))))))))
        let v27 := (h - p)
        have h28 : ((p + v27) = h) := rejoin p26
        let v29 := (h - s)
        have h30 : ((s + v29) = h) := rejoin hyp.2.2.2.2.2.2.1
        let y31 : Nat := ((v27 + 1) + v29)
        have e32 : mingarc l = y31 := by
          unfold mingarc
          exact (ifR (noLe p23) (ifR (noLe p24) (ifL p25 rfl)))
        have p33 : (v15 + v21) ≤ ((v27 + 1) + v29) :=
          (show (v15 + v21) ≤ ((v27 + 1) + v29) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h30) (eqL h22)) (Nat.add_le_add (eqL h16) (Nat.add_le_add bad0 (eqR h28)))) 0 (cat (cat (atVar h) (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v21) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v15) (left (right rfl))) (cat (cat (cat (cat (atVar v27) (atConst 1) (left rfl)) (atVar v29) (left (right rfl))) (atConst 1) (left (left rfl))) (atVar h) (right (left (left rfl)))) (right (left (left (right (right rfl)))))) (both (right (left (right (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar s) (atVar v29) (left (right rfl))) (cat (atVar h) (atConst 4) (left rfl)) (right (left (left rfl)))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar v15) (atVar v21) (left (right rfl))) (cat (atVar p) (atVar v27) (left (right rfl))) (right (left (left (right rfl))))) (left (right (right (right (right rfl)))))) (both (right (left (right (right (right (left rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
        have p34 : ((v27 + 1) + v29) ≤ (v15 + v21) :=
          (show ((v27 + 1) + v29) ≤ (v15 + v21) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h22) (eqL h30)) (Nat.add_le_add (eqL h28) (Nat.add_le_add bad0 (eqR h16)))) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar s) (atVar v29) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar p) (atVar v27) (left (right rfl))) (cat (cat (cat (atVar v15) (atVar v21) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atVar h) (atConst 4) (left rfl)) (right (left (left rfl)))) (right (left (right (right (left rfl)))))) (both (right (left (right (right (right (left rfl)))))))) (cat (cat (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v21) (left (right rfl))) (atVar h) (right (left (left rfl)))) (cat (atVar h) (cat (cat (cat (atVar v27) (atConst 1) (left rfl)) (atVar v29) (left (right rfl))) (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v15) (left (right rfl))) (right (right (left (left rfl))))) (left (right (right (right (right rfl)))))) (both (right (left (right (left (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
        dsimp only [ranked]
        rw [e4,e7,e10,e13,e32]
        exact Eq.trans (show _ = (v15 + v21) from (addEq rfl (ifR (noLe p17) (ifR (noLe p18) (ifL p19 rfl))))) (Nat.le_antisymm p33 p34)
      · intro hs5
        have p6 : (z + 3) ≤ (q + 2) :=
          (show (z + 3) ≤ (q + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.1 hs2)) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (cat (atVar q) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
        let y7 : Nat := ((q + 2) + 1)
        have e8 : endQ l = y7 := by
          unfold endQ maxAt
          exact (ifR (noLe hs5) (ifL p6 rfl))
        refine altLe (v + 4) (r + 3) ?_ ?_
        · intro hs9
          let y10 : Nat := ((r + 3) + 1)
          have e11 : endR l = y10 := by
            unfold endR maxAt
            exact (ifL hs9 rfl)
          have p12 : (v + 4) ≤ (s + 3) :=
            (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
          let y13 : Nat := ((s + 3) + 1)
          have e14 : endS l = y13 := by
            unfold endS maxAt
            exact (ifL p12 rfl)
          have p15 : ((p + 2) + 1) ≤ (h + 4) :=
            (show ((p + 2) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          let v16 := ((h + 4) - ((p + 2) + 1))
          have h17 : ((((p + 2) + 1) + v16) = (h + 4)) := rejoin p15
          have p18 : ((y + 2) + 1) ≤ (((p + 2) + 1) + 1) :=
            (show ((y + 2) + 1) ≤ (((p + 2) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 (Nat.add_le_add bad0 hs2)) 2 (cat (atVar y) (cat (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 3) (left (left (left rfl)))))))
          have p19 : ((z + 3) + 1) ≤ (((p + 2) + 1) + 1) :=
            (show ((z + 3) + 1) ≤ (((p + 2) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs2) 1 (cat (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
          have p20 : (((p + 2) + 1) + 1) ≤ (v + 4) :=
            (show (((p + 2) + 1) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p21 : ((s + 3) + 1) ≤ (h + 4) :=
            (show ((s + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
          let v22 := ((h + 4) - ((s + 3) + 1))
          have h23 : ((((s + 3) + 1) + v22) = (h + 4)) := rejoin p21
          have p24 : (y + 1) ≤ p :=
            (show (y + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 (Nat.add_le_add bad0 hs2)) 0 (cat (atVar y) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
          have p25 : (z + 1) ≤ p :=
            (show (z + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs2) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p26 : p ≤ v :=
            (show p ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p27 : p ≤ h :=
            (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          let v28 := (h - p)
          have h29 : ((p + v28) = h) := rejoin p27
          let v30 := (h - s)
          have h31 : ((s + v30) = h) := rejoin hyp.2.2.2.2.2.2.1
          let y32 : Nat := ((v28 + 1) + v30)
          have e33 : mingarc l = y32 := by
            unfold mingarc
            exact (ifR (noLe p24) (ifR (noLe p25) (ifL p26 rfl)))
          have p34 : (v16 + v22) ≤ ((v28 + 1) + v30) :=
            (show (v16 + v22) ≤ ((v28 + 1) + v30) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h31) (eqL h23)) (Nat.add_le_add (eqL h17) (Nat.add_le_add bad0 (eqR h29)))) 0 (cat (cat (atVar h) (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v22) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v16) (left (right rfl))) (cat (cat (cat (cat (atVar v28) (atConst 1) (left rfl)) (atVar v30) (left (right rfl))) (atConst 1) (left (left rfl))) (atVar h) (right (left (left rfl)))) (right (left (left (right (right rfl)))))) (both (right (left (right (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar s) (atVar v30) (left (right rfl))) (cat (atVar h) (atConst 4) (left rfl)) (right (left (left rfl)))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar v16) (atVar v22) (left (right rfl))) (cat (atVar p) (atVar v28) (left (right rfl))) (right (left (left (right rfl))))) (left (right (right (right (right rfl)))))) (both (right (left (right (right (right (left rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
          have p35 : ((v28 + 1) + v30) ≤ (v16 + v22) :=
            (show ((v28 + 1) + v30) ≤ (v16 + v22) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h23) (eqL h31)) (Nat.add_le_add (eqL h29) (Nat.add_le_add bad0 (eqR h17)))) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar s) (atVar v30) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar p) (atVar v28) (left (right rfl))) (cat (cat (cat (atVar v16) (atVar v22) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atVar h) (atConst 4) (left rfl)) (right (left (left rfl)))) (right (left (right (right (left rfl)))))) (both (right (left (right (right (right (left rfl)))))))) (cat (cat (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v22) (left (right rfl))) (atVar h) (right (left (left rfl)))) (cat (atVar h) (cat (cat (cat (atVar v28) (atConst 1) (left rfl)) (atVar v30) (left (right rfl))) (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v16) (left (right rfl))) (right (right (left (left rfl))))) (left (right (right (right (right rfl)))))) (both (right (left (right (left (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
          dsimp only [ranked]
          rw [e4,e8,e11,e14,e33]
          exact Eq.trans (show _ = (v16 + v22) from (addEq rfl (ifR (noLe p18) (ifR (noLe p19) (ifL p20 rfl))))) (Nat.le_antisymm p34 p35)
        · intro hs9
          have p10 : (z + 3) ≤ (r + 2) :=
            (show (z + 3) ≤ (r + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
          let y11 : Nat := ((r + 2) + 1)
          have e12 : endR l = y11 := by
            unfold endR maxAt
            exact (ifR (noLe hs9) (ifL p10 rfl))
          have p13 : (v + 4) ≤ (s + 3) :=
            (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
          let y14 : Nat := ((s + 3) + 1)
          have e15 : endS l = y14 := by
            unfold endS maxAt
            exact (ifL p13 rfl)
          have p16 : ((p + 2) + 1) ≤ (h + 4) :=
            (show ((p + 2) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
          let v17 := ((h + 4) - ((p + 2) + 1))
          have h18 : ((((p + 2) + 1) + v17) = (h + 4)) := rejoin p16
          have p19 : ((y + 2) + 1) ≤ (((p + 2) + 1) + 1) :=
            (show ((y + 2) + 1) ≤ (((p + 2) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 (Nat.add_le_add bad0 hs2)) 2 (cat (atVar y) (cat (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 3) (left (left (left rfl)))))))
          have p20 : ((z + 3) + 1) ≤ (((p + 2) + 1) + 1) :=
            (show ((z + 3) + 1) ≤ (((p + 2) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs2) 1 (cat (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
          have p21 : (((p + 2) + 1) + 1) ≤ (v + 4) :=
            (show (((p + 2) + 1) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p22 : ((s + 3) + 1) ≤ (h + 4) :=
            (show ((s + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
          let v23 := ((h + 4) - ((s + 3) + 1))
          have h24 : ((((s + 3) + 1) + v23) = (h + 4)) := rejoin p22
          have p25 : (y + 1) ≤ p :=
            (show (y + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.1 (Nat.add_le_add bad0 hs2)) 0 (cat (atVar y) (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (atVar z) (cat (cat (atVar y) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
          have p26 : (z + 1) ≤ p :=
            (show (z + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs2) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (cat (atVar p) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p27 : p ≤ v :=
            (show p ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add hs1 bad0) 0 (cat (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p28 : p ≤ h :=
            (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          let v29 := (h - p)
          have h30 : ((p + v29) = h) := rejoin p28
          let v31 := (h - s)
          have h32 : ((s + v31) = h) := rejoin hyp.2.2.2.2.2.2.1
          let y33 : Nat := ((v29 + 1) + v31)
          have e34 : mingarc l = y33 := by
            unfold mingarc
            exact (ifR (noLe p25) (ifR (noLe p26) (ifL p27 rfl)))
          have p35 : (v17 + v23) ≤ ((v29 + 1) + v31) :=
            (show (v17 + v23) ≤ ((v29 + 1) + v31) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h32) (eqL h24)) (Nat.add_le_add (eqL h18) (Nat.add_le_add bad0 (eqR h30)))) 0 (cat (cat (atVar h) (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v23) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v17) (left (right rfl))) (cat (cat (cat (cat (atVar v29) (atConst 1) (left rfl)) (atVar v31) (left (right rfl))) (atConst 1) (left (left rfl))) (atVar h) (right (left (left rfl)))) (right (left (left (right (right rfl)))))) (both (right (left (right (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar s) (atVar v31) (left (right rfl))) (cat (atVar h) (atConst 4) (left rfl)) (right (left (left rfl)))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar v17) (atVar v23) (left (right rfl))) (cat (atVar p) (atVar v29) (left (right rfl))) (right (left (left (right rfl))))) (left (right (right (right (right rfl)))))) (both (right (left (right (right (right (left rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
          have p36 : ((v29 + 1) + v31) ≤ (v17 + v23) :=
            (show ((v29 + 1) + v31) ≤ (v17 + v23) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h24) (eqL h32)) (Nat.add_le_add (eqL h30) (Nat.add_le_add bad0 (eqR h18)))) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar s) (atVar v31) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar p) (atVar v29) (left (right rfl))) (cat (cat (cat (atVar v17) (atVar v23) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atVar h) (atConst 4) (left rfl)) (right (left (left rfl)))) (right (left (right (right (left rfl)))))) (both (right (left (right (right (right (left rfl)))))))) (cat (cat (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v23) (left (right rfl))) (atVar h) (right (left (left rfl)))) (cat (atVar h) (cat (cat (cat (atVar v29) (atConst 1) (left rfl)) (atVar v31) (left (right rfl))) (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v17) (left (right rfl))) (right (right (left (left rfl))))) (left (right (right (right (right rfl)))))) (both (right (left (right (left (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
          dsimp only [ranked]
          rw [e4,e8,e12,e15,e34]
          exact Eq.trans (show _ = (v17 + v23) from (addEq rfl (ifR (noLe p19) (ifR (noLe p20) (ifL p21 rfl))))) (Nat.le_antisymm p35 p36)
    · intro hs2
      refine altLe (y + 2) (p + 1) ?_ ?_
      · intro hs3
        let y4 : Nat := ((p + 1) + 1)
        have e5 : endP l = y4 := by
          unfold endP maxAt
          exact (ifR (noLe hs1) (ifR (noLe hs2) (ifL hs3 rfl)))
        refine altLe (v + 4) (q + 3) ?_ ?_
        · intro hs6
          let y7 : Nat := ((q + 3) + 1)
          have e8 : endQ l = y7 := by
            unfold endQ maxAt
            exact (ifL hs6 rfl)
          have p9 : (v + 4) ≤ (r + 3) :=
            (show (v + 4) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hs6)) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 3) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
          let y10 : Nat := ((r + 3) + 1)
          have e11 : endR l = y10 := by
            unfold endR maxAt
            exact (ifL p9 rfl)
          have p12 : (v + 4) ≤ (s + 3) :=
            (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
          let y13 : Nat := ((s + 3) + 1)
          have e14 : endS l = y13 := by
            unfold endS maxAt
            exact (ifL p12 rfl)
          have p15 : ((p + 1) + 1) ≤ (h + 4) :=
            (show ((p + 1) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1) (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 3 (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (right (right (left (left rfl))))) (atConst 4) (left (left (left (left rfl))))))))
          let v16 := ((h + 4) - ((p + 1) + 1))
          have h17 : ((((p + 1) + 1) + v16) = (h + 4)) := rejoin p15
          have p18 : ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) :=
            (show ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
          have p19 : (((p + 1) + 1) + 1) ≤ (z + 3) :=
            (show (((p + 1) + 1) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p20 : ((r + 3) + 1) ≤ (h + 4) :=
            (show ((r + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
          let v21 := ((h + 4) - ((r + 3) + 1))
          have h22 : ((((r + 3) + 1) + v21) = (h + 4)) := rejoin p20
          have p23 : ((v + 4) + 1) ≤ (((r + 3) + 1) + 1) :=
            (show ((v + 4) + 1) ≤ (((r + 3) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hs6)) 1 (cat (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 3) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 2) (left (left (left rfl)))))))
          have p24 : (y + 1) ≤ p :=
            (show (y + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p25 : p ≤ z :=
            (show p ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p26 : p ≤ h :=
            (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
          let v27 := (h - p)
          have h28 : ((p + v27) = h) := rejoin p26
          have p29 : (v + 1) ≤ r :=
            (show (v + 1) ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hs6)) 0 (cat (cat (atVar r) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 3) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
          have p30 : r ≤ h :=
            (show r ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (eqL h22) (Nat.zero_le v21))) 0 (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v21) (left (right rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar r) (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v21) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
          let v31 := (h - r)
          have h32 : ((r + v31) = h) := rejoin p30
          let y33 : Nat := ((v27 + 2) + v31)
          have e34 : mingarc l = y33 := by
            unfold mingarc
            exact (ifR (noLe p24) (ifL p25 (addEq rfl (ifR (noLe p29) rfl))))
          have p35 : (v16 + (v21 + 0)) ≤ ((v27 + 2) + v31) :=
            (show (v16 + (v21 + 0)) ≤ ((v27 + 2) + v31) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h22) (eqL h17)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h28) (eqR h32)))) 0 (cat (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v21) (left (right rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v16) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar v27) (atConst 2) (left rfl)) (atVar v31) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left rfl)))) (right (left (left (left (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (cat (cat (atVar v16) (cat (atVar v21) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atVar p) (atVar v27) (left (right rfl))) (cat (atVar r) (atVar v31) (left (right rfl))) (left (right (left (right rfl))))) (right (right (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
          have p36 : ((v27 + 2) + v31) ≤ (v16 + (v21 + 0)) :=
            (show ((v27 + 2) + v31) ≤ (v16 + (v21 + 0)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h32) (eqL h28)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h17) (eqR h22)))) 0 (cat (cat (cat (atVar r) (atVar v31) (left (right rfl))) (cat (atVar p) (atVar v27) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar v16) (cat (atVar v21) (atConst 0) (left rfl)) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left rfl)))) (right (left (left (right (right (left (left rfl)))))))) (cat (cat (cat (atVar h) (atVar h) (both rfl)) (cat (cat (cat (atVar v27) (atConst 2) (left rfl)) (atVar v31) (left (right rfl))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v16) (left (right rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v21) (left (right rfl))) (left (right (left (right rfl))))) (right (right (right (right (left (left rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
          dsimp only [ranked]
          rw [e5,e8,e11,e14,e34]
          exact Eq.trans (show _ = (v16 + (v21 + 0)) from (addEq rfl (ifR (noLe p18) (ifL p19 (addEq rfl (ifR (noLe p23) rfl)))))) (Nat.le_antisymm p35 p36)
        · intro hs6
          refine altLe (z + 3) (q + 2) ?_ ?_
          · intro hs7
            let y8 : Nat := ((q + 2) + 1)
            have e9 : endQ l = y8 := by
              unfold endQ maxAt
              exact (ifR (noLe hs6) (ifL hs7 rfl))
            refine altLe (v + 4) (r + 3) ?_ ?_
            · intro hs10
              let y11 : Nat := ((r + 3) + 1)
              have e12 : endR l = y11 := by
                unfold endR maxAt
                exact (ifL hs10 rfl)
              have p13 : (v + 4) ≤ (s + 3) :=
                (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y14 : Nat := ((s + 3) + 1)
              have e15 : endS l = y14 := by
                unfold endS maxAt
                exact (ifL p13 rfl)
              have p16 : ((p + 1) + 1) ≤ (h + 4) :=
                (show ((p + 1) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
              let v17 := ((h + 4) - ((p + 1) + 1))
              have h18 : ((((p + 1) + 1) + v17) = (h + 4)) := rejoin p16
              have p19 : ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) :=
                (show ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
              have p20 : (((p + 1) + 1) + 1) ≤ (z + 3) :=
                (show (((p + 1) + 1) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p21 : ((r + 3) + 1) ≤ (h + 4) :=
                (show ((r + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
              let v22 := ((h + 4) - ((r + 3) + 1))
              have h23 : ((((r + 3) + 1) + v22) = (h + 4)) := rejoin p21
              have p24 : ((v + 4) + 1) ≤ (((r + 3) + 1) + 1) :=
                (show ((v + 4) + 1) ≤ (((r + 3) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs10) 1 (cat (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
              have p25 : (y + 1) ≤ p :=
                (show (y + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p26 : p ≤ z :=
                (show p ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p27 : p ≤ h :=
                (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v28 := (h - p)
              have h29 : ((p + v28) = h) := rejoin p27
              have p30 : (v + 1) ≤ r :=
                (show (v + 1) ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs10) 0 (cat (cat (atVar r) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p31 : r ≤ h :=
                (show r ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (eqL h23) (Nat.zero_le v22))) 0 (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v22) (left (right rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar r) (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v22) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
              let v32 := (h - r)
              have h33 : ((r + v32) = h) := rejoin p31
              let y34 : Nat := ((v28 + 2) + v32)
              have e35 : mingarc l = y34 := by
                unfold mingarc
                exact (ifR (noLe p25) (ifL p26 (addEq rfl (ifR (noLe p30) rfl))))
              have p36 : (v17 + (v22 + 0)) ≤ ((v28 + 2) + v32) :=
                (show (v17 + (v22 + 0)) ≤ ((v28 + 2) + v32) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h23) (eqL h18)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h29) (eqR h33)))) 0 (cat (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v22) (left (right rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v17) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar v28) (atConst 2) (left rfl)) (atVar v32) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left rfl)))) (right (left (left (left (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (cat (cat (atVar v17) (cat (atVar v22) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atVar p) (atVar v28) (left (right rfl))) (cat (atVar r) (atVar v32) (left (right rfl))) (left (right (left (right rfl))))) (right (right (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
              have p37 : ((v28 + 2) + v32) ≤ (v17 + (v22 + 0)) :=
                (show ((v28 + 2) + v32) ≤ (v17 + (v22 + 0)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h33) (eqL h29)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h18) (eqR h23)))) 0 (cat (cat (cat (atVar r) (atVar v32) (left (right rfl))) (cat (atVar p) (atVar v28) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar v17) (cat (atVar v22) (atConst 0) (left rfl)) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left rfl)))) (right (left (left (right (right (left (left rfl)))))))) (cat (cat (cat (atVar h) (atVar h) (both rfl)) (cat (cat (cat (atVar v28) (atConst 2) (left rfl)) (atVar v32) (left (right rfl))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v17) (left (right rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v22) (left (right rfl))) (left (right (left (right rfl))))) (right (right (right (right (left (left rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
              dsimp only [ranked]
              rw [e5,e9,e12,e15,e35]
              exact Eq.trans (show _ = (v17 + (v22 + 0)) from (addEq rfl (ifR (noLe p19) (ifL p20 (addEq rfl (ifR (noLe p24) rfl)))))) (Nat.le_antisymm p36 p37)
            · intro hs10
              have p11 : (z + 3) ≤ (r + 2) :=
                (show (z + 3) ≤ (r + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y12 : Nat := ((r + 2) + 1)
              have e13 : endR l = y12 := by
                unfold endR maxAt
                exact (ifR (noLe hs10) (ifL p11 rfl))
              have p14 : (v + 4) ≤ (s + 3) :=
                (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y15 : Nat := ((s + 3) + 1)
              have e16 : endS l = y15 := by
                unfold endS maxAt
                exact (ifL p14 rfl)
              have p17 : ((p + 1) + 1) ≤ (h + 4) :=
                (show ((p + 1) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
              let v18 := ((h + 4) - ((p + 1) + 1))
              have h19 : ((((p + 1) + 1) + v18) = (h + 4)) := rejoin p17
              have p20 : ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) :=
                (show ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
              have p21 : (((p + 1) + 1) + 1) ≤ (z + 3) :=
                (show (((p + 1) + 1) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p22 : ((r + 2) + 1) ≤ (h + 4) :=
                (show ((r + 2) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
              let v23 := ((h + 4) - ((r + 2) + 1))
              have h24 : ((((r + 2) + 1) + v23) = (h + 4)) := rejoin p22
              have p25 : (((r + 2) + 1) + 1) ≤ (v + 4) :=
                (show (((r + 2) + 1) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs10 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p26 : ((s + 3) + 1) ≤ (h + 4) :=
                (show ((s + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let v27 := ((h + 4) - ((s + 3) + 1))
              have h28 : ((((s + 3) + 1) + v27) = (h + 4)) := rejoin p26
              have p29 : (y + 1) ≤ p :=
                (show (y + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p30 : p ≤ z :=
                (show p ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p31 : p ≤ h :=
                (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v32 := (h - p)
              have h33 : ((p + v32) = h) := rejoin p31
              have p34 : r ≤ v :=
                (show r ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add hs10 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p35 : r ≤ h :=
                (show r ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 0 (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (atVar r) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
              let v36 := (h - r)
              have h37 : ((r + v36) = h) := rejoin p35
              let v38 := (h - s)
              have h39 : ((s + v38) = h) := rejoin hyp.2.2.2.2.2.2.1
              let y40 : Nat := ((v32 + 2) + ((v36 + 1) + v38))
              have e41 : mingarc l = y40 := by
                unfold mingarc
                exact (ifR (noLe p29) (ifL p30 (addEq rfl (ifL p34 rfl))))
              have p42 : (v18 + (v23 + v27)) ≤ ((v32 + 2) + ((v36 + 1) + v38)) :=
                (show (v18 + (v23 + v27)) ≤ ((v32 + 2) + ((v36 + 1) + v38)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h39) (Nat.add_le_add (eqL h28) (eqL h24))) (Nat.add_le_add (Nat.add_le_add (eqL h19) bad0) (Nat.add_le_add (eqR h33) (eqR h37)))) 0 (cat (cat (atVar h) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v27) (left (right rfl))) (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v23) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v18) (left (right rfl))) (cat (cat (cat (atVar v32) (atConst 2) (left rfl)) (cat (cat (atVar v36) (atConst 1) (left rfl)) (atVar v38) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (left (right (right (right rfl)))))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (left (left (right (right (right rfl))))))))))) (cat (cat (cat (cat (atVar s) (atVar v38) (left (right rfl))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left rfl)))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar v18) (cat (atVar v23) (atVar v27) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (atVar p) (atVar v32) (left (right rfl))) (cat (atVar r) (atVar v36) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (left (left (left (right (right rfl))))))))) (both (right (right (left (right (right (right (right (right (left rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              have p43 : ((v32 + 2) + ((v36 + 1) + v38)) ≤ (v18 + (v23 + v27)) :=
                (show ((v32 + 2) + ((v36 + 1) + v38)) ≤ (v18 + (v23 + v27)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h28) (Nat.add_le_add (eqL h39) (eqL h37))) (Nat.add_le_add (Nat.add_le_add (eqL h33) bad0) (Nat.add_le_add (eqR h19) (eqR h24)))) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar s) (atVar v38) (left (right rfl))) (cat (atVar r) (atVar v36) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (atVar p) (atVar v32) (left (right rfl))) (cat (cat (atVar v18) (cat (atVar v23) (atVar v27) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (right (right (right (left (left rfl))))))))))) (cat (cat (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v27) (left (right rfl))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left rfl)))) (cat (cat (atVar h) (cat (cat (atVar v32) (atConst 2) (left rfl)) (cat (cat (atVar v36) (atConst 1) (left rfl)) (atVar v38) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v18) (left (right rfl))) (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v23) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (right (right (left (left (left rfl))))))))) (both (right (right (left (right (right (left (right (right (right rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              dsimp only [ranked]
              rw [e5,e9,e13,e16,e41]
              exact Eq.trans (show _ = (v18 + (v23 + v27)) from (addEq rfl (ifR (noLe p20) (ifL p21 (addEq rfl (ifL p25 rfl)))))) (Nat.le_antisymm p42 p43)
          · intro hs7
            have p8 : (y + 2) ≤ (q + 1) :=
              (show (y + 2) ≤ (q + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar q) (right (left rfl))) (atConst 1) (left (left rfl))))))
            let y9 : Nat := ((q + 1) + 1)
            have e10 : endQ l = y9 := by
              unfold endQ maxAt
              exact (ifR (noLe hs6) (ifR (noLe hs7) (ifL p8 rfl)))
            refine altLe (v + 4) (r + 3) ?_ ?_
            · intro hs11
              let y12 : Nat := ((r + 3) + 1)
              have e13 : endR l = y12 := by
                unfold endR maxAt
                exact (ifL hs11 rfl)
              have p14 : (v + 4) ≤ (s + 3) :=
                (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y15 : Nat := ((s + 3) + 1)
              have e16 : endS l = y15 := by
                unfold endS maxAt
                exact (ifL p14 rfl)
              have p17 : ((p + 1) + 1) ≤ (h + 4) :=
                (show ((p + 1) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
              let v18 := ((h + 4) - ((p + 1) + 1))
              have h19 : ((((p + 1) + 1) + v18) = (h + 4)) := rejoin p17
              have p20 : ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) :=
                (show ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
              have p21 : (((p + 1) + 1) + 1) ≤ (z + 3) :=
                (show (((p + 1) + 1) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p22 : ((r + 3) + 1) ≤ (h + 4) :=
                (show ((r + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
              let v23 := ((h + 4) - ((r + 3) + 1))
              have h24 : ((((r + 3) + 1) + v23) = (h + 4)) := rejoin p22
              have p25 : ((v + 4) + 1) ≤ (((r + 3) + 1) + 1) :=
                (show ((v + 4) + 1) ≤ (((r + 3) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs11) 1 (cat (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
              have p26 : (y + 1) ≤ p :=
                (show (y + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p27 : p ≤ z :=
                (show p ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p28 : p ≤ h :=
                (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v29 := (h - p)
              have h30 : ((p + v29) = h) := rejoin p28
              have p31 : (v + 1) ≤ r :=
                (show (v + 1) ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs11) 0 (cat (cat (atVar r) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p32 : r ≤ h :=
                (show r ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (eqL h24) (Nat.zero_le v23))) 0 (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v23) (left (right rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar r) (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v23) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
              let v33 := (h - r)
              have h34 : ((r + v33) = h) := rejoin p32
              let y35 : Nat := ((v29 + 2) + v33)
              have e36 : mingarc l = y35 := by
                unfold mingarc
                exact (ifR (noLe p26) (ifL p27 (addEq rfl (ifR (noLe p31) rfl))))
              have p37 : (v18 + (v23 + 0)) ≤ ((v29 + 2) + v33) :=
                (show (v18 + (v23 + 0)) ≤ ((v29 + 2) + v33) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h24) (eqL h19)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h30) (eqR h34)))) 0 (cat (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v23) (left (right rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v18) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar v29) (atConst 2) (left rfl)) (atVar v33) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left rfl)))) (right (left (left (left (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (cat (cat (atVar v18) (cat (atVar v23) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atVar p) (atVar v29) (left (right rfl))) (cat (atVar r) (atVar v33) (left (right rfl))) (left (right (left (right rfl))))) (right (right (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
              have p38 : ((v29 + 2) + v33) ≤ (v18 + (v23 + 0)) :=
                (show ((v29 + 2) + v33) ≤ (v18 + (v23 + 0)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h34) (eqL h30)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h19) (eqR h24)))) 0 (cat (cat (cat (atVar r) (atVar v33) (left (right rfl))) (cat (atVar p) (atVar v29) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar v18) (cat (atVar v23) (atConst 0) (left rfl)) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left rfl)))) (right (left (left (right (right (left (left rfl)))))))) (cat (cat (cat (atVar h) (atVar h) (both rfl)) (cat (cat (cat (atVar v29) (atConst 2) (left rfl)) (atVar v33) (left (right rfl))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v18) (left (right rfl))) (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v23) (left (right rfl))) (left (right (left (right rfl))))) (right (right (right (right (left (left rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
              dsimp only [ranked]
              rw [e5,e10,e13,e16,e36]
              exact Eq.trans (show _ = (v18 + (v23 + 0)) from (addEq rfl (ifR (noLe p20) (ifL p21 (addEq rfl (ifR (noLe p25) rfl)))))) (Nat.le_antisymm p37 p38)
            · intro hs11
              have p12 : (z + 3) ≤ (r + 2) :=
                (show (z + 3) ≤ (r + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y13 : Nat := ((r + 2) + 1)
              have e14 : endR l = y13 := by
                unfold endR maxAt
                exact (ifR (noLe hs11) (ifL p12 rfl))
              have p15 : (v + 4) ≤ (s + 3) :=
                (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y16 : Nat := ((s + 3) + 1)
              have e17 : endS l = y16 := by
                unfold endS maxAt
                exact (ifL p15 rfl)
              have p18 : ((p + 1) + 1) ≤ (h + 4) :=
                (show ((p + 1) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
              let v19 := ((h + 4) - ((p + 1) + 1))
              have h20 : ((((p + 1) + 1) + v19) = (h + 4)) := rejoin p18
              have p21 : ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) :=
                (show ((y + 2) + 1) ≤ (((p + 1) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 1 (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
              have p22 : (((p + 1) + 1) + 1) ≤ (z + 3) :=
                (show (((p + 1) + 1) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p23 : ((r + 2) + 1) ≤ (h + 4) :=
                (show ((r + 2) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
              let v24 := ((h + 4) - ((r + 2) + 1))
              have h25 : ((((r + 2) + 1) + v24) = (h + 4)) := rejoin p23
              have p26 : (((r + 2) + 1) + 1) ≤ (v + 4) :=
                (show (((r + 2) + 1) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs11 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p27 : ((s + 3) + 1) ≤ (h + 4) :=
                (show ((s + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let v28 := ((h + 4) - ((s + 3) + 1))
              have h29 : ((((s + 3) + 1) + v28) = (h + 4)) := rejoin p27
              have p30 : (y + 1) ≤ p :=
                (show (y + 1) ≤ p from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs3) 0 (cat (cat (atVar p) (atConst 1) (left rfl)) (cat (atVar y) (atConst 2) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 1) (left rfl)) (cat (atVar p) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p31 : p ≤ z :=
                (show p ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add hs2 bad0) 0 (cat (cat (cat (atVar p) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p32 : p ≤ h :=
                (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v33 := (h - p)
              have h34 : ((p + v33) = h) := rejoin p32
              have p35 : r ≤ v :=
                (show r ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add hs11 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p36 : r ≤ h :=
                (show r ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 0 (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (atVar r) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
              let v37 := (h - r)
              have h38 : ((r + v37) = h) := rejoin p36
              let v39 := (h - s)
              have h40 : ((s + v39) = h) := rejoin hyp.2.2.2.2.2.2.1
              let y41 : Nat := ((v33 + 2) + ((v37 + 1) + v39))
              have e42 : mingarc l = y41 := by
                unfold mingarc
                exact (ifR (noLe p30) (ifL p31 (addEq rfl (ifL p35 rfl))))
              have p43 : (v19 + (v24 + v28)) ≤ ((v33 + 2) + ((v37 + 1) + v39)) :=
                (show (v19 + (v24 + v28)) ≤ ((v33 + 2) + ((v37 + 1) + v39)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h40) (Nat.add_le_add (eqL h29) (eqL h25))) (Nat.add_le_add (Nat.add_le_add (eqL h20) bad0) (Nat.add_le_add (eqR h34) (eqR h38)))) 0 (cat (cat (atVar h) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v28) (left (right rfl))) (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v24) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v19) (left (right rfl))) (cat (cat (cat (atVar v33) (atConst 2) (left rfl)) (cat (cat (atVar v37) (atConst 1) (left rfl)) (atVar v39) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (left (right (right (right rfl)))))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (left (left (right (right (right rfl))))))))))) (cat (cat (cat (cat (atVar s) (atVar v39) (left (right rfl))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left rfl)))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar v19) (cat (atVar v24) (atVar v28) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (atVar p) (atVar v33) (left (right rfl))) (cat (atVar r) (atVar v37) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (left (left (left (right (right rfl))))))))) (both (right (right (left (right (right (right (right (right (left rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              have p44 : ((v33 + 2) + ((v37 + 1) + v39)) ≤ (v19 + (v24 + v28)) :=
                (show ((v33 + 2) + ((v37 + 1) + v39)) ≤ (v19 + (v24 + v28)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h29) (Nat.add_le_add (eqL h40) (eqL h38))) (Nat.add_le_add (Nat.add_le_add (eqL h34) bad0) (Nat.add_le_add (eqR h20) (eqR h25)))) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar s) (atVar v39) (left (right rfl))) (cat (atVar r) (atVar v37) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (atVar p) (atVar v33) (left (right rfl))) (cat (cat (atVar v19) (cat (atVar v24) (atVar v28) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (right (right (right (left (left rfl))))))))))) (cat (cat (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v28) (left (right rfl))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left rfl)))) (cat (cat (atVar h) (cat (cat (atVar v33) (atConst 2) (left rfl)) (cat (cat (atVar v37) (atConst 1) (left rfl)) (atVar v39) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v19) (left (right rfl))) (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v24) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (right (right (left (left (left rfl))))))))) (both (right (right (left (right (right (left (right (right (right rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              dsimp only [ranked]
              rw [e5,e10,e14,e17,e42]
              exact Eq.trans (show _ = (v19 + (v24 + v28)) from (addEq rfl (ifR (noLe p21) (ifL p22 (addEq rfl (ifL p26 rfl)))))) (Nat.le_antisymm p43 p44)
      · intro hs3
        let y4 : Nat := (p + 1)
        have e5 : endP l = y4 := by
          unfold endP maxAt
          exact (ifR (noLe hs1) (ifR (noLe hs2) (ifR (noLe hs3) (ifL hyp.2.2.2.2.2.2.2.1 rfl))))
        refine altLe (v + 4) (q + 3) ?_ ?_
        · intro hs6
          let y7 : Nat := ((q + 3) + 1)
          have e8 : endQ l = y7 := by
            unfold endQ maxAt
            exact (ifL hs6 rfl)
          have p9 : (v + 4) ≤ (r + 3) :=
            (show (v + 4) ≤ (r + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.1 hs6)) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (right (left (right rfl)))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (atVar r) (cat (atVar q) (atConst 3) (left rfl)) (right (left rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
          let y10 : Nat := ((r + 3) + 1)
          have e11 : endR l = y10 := by
            unfold endR maxAt
            exact (ifL p9 rfl)
          have p12 : (v + 4) ≤ (s + 3) :=
            (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
          let y13 : Nat := ((s + 3) + 1)
          have e14 : endS l = y13 := by
            unfold endS maxAt
            exact (ifL p12 rfl)
          have p15 : (p + 1) ≤ (h + 4) :=
            (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1) (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 4 (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (right (right (left (left rfl))))) (atConst 5) (left (left (left (left rfl))))))))
          let v16 := ((h + 4) - (p + 1))
          have h17 : (((p + 1) + v16) = (h + 4)) := rejoin p15
          have p18 : ((q + 3) + 1) ≤ (h + 4) :=
            (show ((q + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1) (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1)) 0 (cat (cat (atVar r) (atVar q) (right (left rfl))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (right (left (left (right rfl))))) (cat (cat (cat (atVar s) (atVar r) (right (left rfl))) (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (right (right (left (left rfl))))) (atConst 1) (left (left (left (left rfl))))))))
          let v19 := ((h + 4) - ((q + 3) + 1))
          have h20 : ((((q + 3) + 1) + v19) = (h + 4)) := rejoin p18
          have p21 : ((z + 3) + 1) ≤ (((q + 3) + 1) + 1) :=
            (show ((z + 3) + 1) ≤ (((q + 3) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs6 hyp.2.2.1)) 2 (cat (cat (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right (left rfl)))) (atConst 3) (left (left (left rfl)))))))
          have p22 : ((v + 4) + 1) ≤ (((q + 3) + 1) + 1) :=
            (show ((v + 4) + 1) ≤ (((q + 3) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs6) 1 (cat (cat (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atConst 3) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
          have p23 : p ≤ y :=
            (show p ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p24 : p ≤ h :=
            (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 (eqL h20)) (Nat.add_le_add (Nat.zero_le v19) hyp.2.2.2.1)) 0 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v19) (left (right rfl))) (left (right (right rfl)))) (cat (atConst 0) (atVar p) (right rfl)) (left (right (left (left rfl))))) (cat (cat (cat (atVar p) (cat (atVar h) (atConst 4) (left rfl)) (right (left rfl))) (cat (atVar v19) (atVar q) (right (left rfl))) (left (left (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))))))
          let v25 := (h - p)
          have h26 : ((p + v25) = h) := rejoin p24
          have p27 : (z + 1) ≤ q :=
            (show (z + 1) ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hs6 hyp.2.2.1)) 0 (cat (cat (atVar q) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar z) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 3) (left rfl)) (atVar v) (left (right rfl))) (right (right (left rfl)))) (atConst 1) (left (left (left rfl)))))))
          have p28 : (v + 1) ≤ q :=
            (show (v + 1) ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs6) 0 (cat (cat (atVar q) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (atVar q) (atConst 3) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
          have p29 : q ≤ h :=
            (show q ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (eqL h20) (Nat.zero_le v19))) 0 (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v19) (left (right rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar q) (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v19) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
          let v30 := (h - q)
          have h31 : ((q + v30) = h) := rejoin p29
          let y32 : Nat := ((v25 + 3) + v30)
          have e33 : mingarc l = y32 := by
            unfold mingarc
            exact (ifL p23 (addEq rfl (ifR (noLe p27) (ifR (noLe p28) rfl))))
          have p34 : (v16 + (v19 + 0)) ≤ ((v25 + 3) + v30) :=
            (show (v16 + (v19 + 0)) ≤ ((v25 + 3) + v30) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h20) (eqL h17)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h26) (eqR h31)))) 0 (cat (cat (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v19) (left (right rfl))) (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v16) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (cat (atVar v25) (atConst 3) (left rfl)) (atVar v30) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left rfl)))) (right (left (left (left (left (right (right rfl)))))))) (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (cat (cat (atVar v16) (cat (atVar v19) (atConst 0) (left rfl)) (left (right rfl))) (cat (cat (atVar p) (atVar v25) (left (right rfl))) (cat (atVar q) (atVar v30) (left (right rfl))) (left (right (left (right rfl))))) (right (right (left (left (right (right rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
          have p35 : ((v25 + 3) + v30) ≤ (v16 + (v19 + 0)) :=
            (show ((v25 + 3) + v30) ≤ (v16 + (v19 + 0)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqL h31) (eqL h26)) (Nat.add_le_add bad0 (Nat.add_le_add (eqR h17) (eqR h20)))) 0 (cat (cat (cat (atVar q) (atVar v30) (left (right rfl))) (cat (atVar p) (atVar v25) (left (right rfl))) (right (left (right (left rfl))))) (cat (cat (cat (atVar v16) (cat (atVar v19) (atConst 0) (left rfl)) (left (right rfl))) (atConst 1) (left (left rfl))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left rfl)))) (right (left (left (right (right (left (left rfl)))))))) (cat (cat (cat (atVar h) (atVar h) (both rfl)) (cat (cat (cat (atVar v25) (atConst 3) (left rfl)) (atVar v30) (left (right rfl))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v16) (left (right rfl))) (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v19) (left (right rfl))) (left (right (left (right rfl))))) (right (right (right (right (left (left rfl))))))) (left (right (right (right (right (right (right rfl)))))))) (atConst 1) (left (left (left (left (left (left (left rfl)))))))))))
          dsimp only [ranked]
          rw [e5,e8,e11,e14,e33]
          exact Eq.trans (show _ = (v16 + (v19 + 0)) from (addEq rfl (ifL hs3 (addEq rfl (ifR (noLe p21) (ifR (noLe p22) rfl)))))) (Nat.le_antisymm p34 p35)
        · intro hs6
          refine altLe (z + 3) (q + 2) ?_ ?_
          · intro hs7
            let y8 : Nat := ((q + 2) + 1)
            have e9 : endQ l = y8 := by
              unfold endQ maxAt
              exact (ifR (noLe hs6) (ifL hs7 rfl))
            refine altLe (v + 4) (r + 3) ?_ ?_
            · intro hs10
              let y11 : Nat := ((r + 3) + 1)
              have e12 : endR l = y11 := by
                unfold endR maxAt
                exact (ifL hs10 rfl)
              have p13 : (v + 4) ≤ (s + 3) :=
                (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y14 : Nat := ((s + 3) + 1)
              have e15 : endS l = y14 := by
                unfold endS maxAt
                exact (ifL p13 rfl)
              have p16 : (p + 1) ≤ (h + 4) :=
                (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 4 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 5) (left (left (left (left rfl))))))))
              let v17 := ((h + 4) - (p + 1))
              have h18 : (((p + 1) + v17) = (h + 4)) := rejoin p16
              have p19 : ((q + 2) + 1) ≤ (h + 4) :=
                (show ((q + 2) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 1 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v20 := ((h + 4) - ((q + 2) + 1))
              have h21 : ((((q + 2) + 1) + v20) = (h + 4)) := rejoin p19
              have p22 : ((z + 3) + 1) ≤ (((q + 2) + 1) + 1) :=
                (show ((z + 3) + 1) ≤ (((q + 2) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs7) 1 (cat (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
              have p23 : (((q + 2) + 1) + 1) ≤ (v + 4) :=
                (show (((q + 2) + 1) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs6 bad0) 0 (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p24 : ((s + 3) + 1) ≤ (h + 4) :=
                (show ((s + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let v25 := ((h + 4) - ((s + 3) + 1))
              have h26 : ((((s + 3) + 1) + v25) = (h + 4)) := rejoin p24
              have p27 : p ≤ y :=
                (show p ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p28 : p ≤ h :=
                (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v29 := (h - p)
              have h30 : ((p + v29) = h) := rejoin p28
              have p31 : (z + 1) ≤ q :=
                (show (z + 1) ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs7) 0 (cat (cat (atVar q) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p32 : q ≤ v :=
                (show q ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add hs6 bad0) 0 (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar q) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p33 : q ≤ h :=
                (show q ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs6)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar q) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v34 := (h - q)
              have h35 : ((q + v34) = h) := rejoin p33
              let v36 := (h - s)
              have h37 : ((s + v36) = h) := rejoin hyp.2.2.2.2.2.2.1
              let y38 : Nat := ((v29 + 3) + ((v34 + 1) + v36))
              have e39 : mingarc l = y38 := by
                unfold mingarc
                exact (ifL p27 (addEq rfl (ifR (noLe p31) (ifL p32 rfl))))
              have p40 : (v17 + (v20 + v25)) ≤ ((v29 + 3) + ((v34 + 1) + v36)) :=
                (show (v17 + (v20 + v25)) ≤ ((v29 + 3) + ((v34 + 1) + v36)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h37) (Nat.add_le_add (eqL h26) (eqL h21))) (Nat.add_le_add (Nat.add_le_add (eqL h18) bad0) (Nat.add_le_add (eqR h30) (eqR h35)))) 0 (cat (cat (atVar h) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v25) (left (right rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v20) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v17) (left (right rfl))) (cat (cat (cat (atVar v29) (atConst 3) (left rfl)) (cat (cat (atVar v34) (atConst 1) (left rfl)) (atVar v36) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (left (right (right (right rfl)))))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (left (left (right (right (right rfl))))))))))) (cat (cat (cat (cat (atVar s) (atVar v36) (left (right rfl))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left rfl)))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar v17) (cat (atVar v20) (atVar v25) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (atVar p) (atVar v29) (left (right rfl))) (cat (atVar q) (atVar v34) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (left (left (left (right (right rfl))))))))) (both (right (right (left (right (right (right (right (right (left rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              have p41 : ((v29 + 3) + ((v34 + 1) + v36)) ≤ (v17 + (v20 + v25)) :=
                (show ((v29 + 3) + ((v34 + 1) + v36)) ≤ (v17 + (v20 + v25)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h26) (Nat.add_le_add (eqL h37) (eqL h35))) (Nat.add_le_add (Nat.add_le_add (eqL h30) bad0) (Nat.add_le_add (eqR h18) (eqR h21)))) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar s) (atVar v36) (left (right rfl))) (cat (atVar q) (atVar v34) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (atVar p) (atVar v29) (left (right rfl))) (cat (cat (atVar v17) (cat (atVar v20) (atVar v25) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (right (right (right (left (left rfl))))))))))) (cat (cat (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v25) (left (right rfl))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left rfl)))) (cat (cat (atVar h) (cat (cat (atVar v29) (atConst 3) (left rfl)) (cat (cat (atVar v34) (atConst 1) (left rfl)) (atVar v36) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v17) (left (right rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v20) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (right (right (left (left (left rfl))))))))) (both (right (right (left (right (right (left (right (right (right rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              dsimp only [ranked]
              rw [e5,e9,e12,e15,e39]
              exact Eq.trans (show _ = (v17 + (v20 + v25)) from (addEq rfl (ifL hs3 (addEq rfl (ifR (noLe p22) (ifL p23 rfl)))))) (Nat.le_antisymm p40 p41)
            · intro hs10
              have p11 : (z + 3) ≤ (r + 2) :=
                (show (z + 3) ≤ (r + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y12 : Nat := ((r + 2) + 1)
              have e13 : endR l = y12 := by
                unfold endR maxAt
                exact (ifR (noLe hs10) (ifL p11 rfl))
              have p14 : (v + 4) ≤ (s + 3) :=
                (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y15 : Nat := ((s + 3) + 1)
              have e16 : endS l = y15 := by
                unfold endS maxAt
                exact (ifL p14 rfl)
              have p17 : (p + 1) ≤ (h + 4) :=
                (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 4 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 5) (left (left (left (left rfl))))))))
              let v18 := ((h + 4) - (p + 1))
              have h19 : (((p + 1) + v18) = (h + 4)) := rejoin p17
              have p20 : ((q + 2) + 1) ≤ (h + 4) :=
                (show ((q + 2) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs6)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
              let v21 := ((h + 4) - ((q + 2) + 1))
              have h22 : ((((q + 2) + 1) + v21) = (h + 4)) := rejoin p20
              have p23 : ((z + 3) + 1) ≤ (((q + 2) + 1) + 1) :=
                (show ((z + 3) + 1) ≤ (((q + 2) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs7) 1 (cat (cat (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
              have p24 : (((q + 2) + 1) + 1) ≤ (v + 4) :=
                (show (((q + 2) + 1) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs6 bad0) 0 (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p25 : ((s + 3) + 1) ≤ (h + 4) :=
                (show ((s + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let v26 := ((h + 4) - ((s + 3) + 1))
              have h27 : ((((s + 3) + 1) + v26) = (h + 4)) := rejoin p25
              have p28 : p ≤ y :=
                (show p ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p29 : p ≤ h :=
                (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v30 := (h - p)
              have h31 : ((p + v30) = h) := rejoin p29
              have p32 : (z + 1) ≤ q :=
                (show (z + 1) ≤ q from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs7) 0 (cat (cat (atVar q) (atConst 1) (left rfl)) (cat (atVar z) (atConst 3) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 1) (left rfl)) (cat (atVar q) (atConst 2) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p33 : q ≤ v :=
                (show q ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add hs6 bad0) 0 (cat (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar q) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p34 : q ≤ h :=
                (show q ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs6)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar q) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v35 := (h - q)
              have h36 : ((q + v35) = h) := rejoin p34
              let v37 := (h - s)
              have h38 : ((s + v37) = h) := rejoin hyp.2.2.2.2.2.2.1
              let y39 : Nat := ((v30 + 3) + ((v35 + 1) + v37))
              have e40 : mingarc l = y39 := by
                unfold mingarc
                exact (ifL p28 (addEq rfl (ifR (noLe p32) (ifL p33 rfl))))
              have p41 : (v18 + (v21 + v26)) ≤ ((v30 + 3) + ((v35 + 1) + v37)) :=
                (show (v18 + (v21 + v26)) ≤ ((v30 + 3) + ((v35 + 1) + v37)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h38) (Nat.add_le_add (eqL h27) (eqL h22))) (Nat.add_le_add (Nat.add_le_add (eqL h19) bad0) (Nat.add_le_add (eqR h31) (eqR h36)))) 0 (cat (cat (atVar h) (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v26) (left (right rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v21) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v18) (left (right rfl))) (cat (cat (cat (atVar v30) (atConst 3) (left rfl)) (cat (cat (atVar v35) (atConst 1) (left rfl)) (atVar v37) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (left (right (right (right rfl)))))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (left (left (right (right (right rfl))))))))))) (cat (cat (cat (cat (atVar s) (atVar v37) (left (right rfl))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left rfl)))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar v18) (cat (atVar v21) (atVar v26) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (atVar p) (atVar v30) (left (right rfl))) (cat (atVar q) (atVar v35) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (left (left (left (right (right rfl))))))))) (both (right (right (left (right (right (right (right (right (left rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              have p42 : ((v30 + 3) + ((v35 + 1) + v37)) ≤ (v18 + (v21 + v26)) :=
                (show ((v30 + 3) + ((v35 + 1) + v37)) ≤ (v18 + (v21 + v26)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h27) (Nat.add_le_add (eqL h38) (eqL h36))) (Nat.add_le_add (Nat.add_le_add (eqL h31) bad0) (Nat.add_le_add (eqR h19) (eqR h22)))) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar s) (atVar v37) (left (right rfl))) (cat (atVar q) (atVar v35) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (atVar p) (atVar v30) (left (right rfl))) (cat (cat (atVar v18) (cat (atVar v21) (atVar v26) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (right (right (right (left (left rfl))))))))))) (cat (cat (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v26) (left (right rfl))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left rfl)))) (cat (cat (atVar h) (cat (cat (atVar v30) (atConst 3) (left rfl)) (cat (cat (atVar v35) (atConst 1) (left rfl)) (atVar v37) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v18) (left (right rfl))) (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v21) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (right (right (left (left (left rfl))))))))) (both (right (right (left (right (right (left (right (right (right rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              dsimp only [ranked]
              rw [e5,e9,e13,e16,e40]
              exact Eq.trans (show _ = (v18 + (v21 + v26)) from (addEq rfl (ifL hs3 (addEq rfl (ifR (noLe p23) (ifL p24 rfl)))))) (Nat.le_antisymm p41 p42)
          · intro hs7
            have p8 : (y + 2) ≤ (q + 1) :=
              (show (y + 2) ≤ (q + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar q) (right (left rfl))) (atConst 1) (left (left rfl))))))
            let y9 : Nat := ((q + 1) + 1)
            have e10 : endQ l = y9 := by
              unfold endQ maxAt
              exact (ifR (noLe hs6) (ifR (noLe hs7) (ifL p8 rfl)))
            refine altLe (v + 4) (r + 3) ?_ ?_
            · intro hs11
              let y12 : Nat := ((r + 3) + 1)
              have e13 : endR l = y12 := by
                unfold endR maxAt
                exact (ifL hs11 rfl)
              have p14 : (v + 4) ≤ (s + 3) :=
                (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y15 : Nat := ((s + 3) + 1)
              have e16 : endS l = y15 := by
                unfold endS maxAt
                exact (ifL p14 rfl)
              have p17 : (p + 1) ≤ (h + 4) :=
                (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 4 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 5) (left (left (left (left rfl))))))))
              let v18 := ((h + 4) - (p + 1))
              have h19 : (((p + 1) + v18) = (h + 4)) := rejoin p17
              have p20 : ((q + 1) + 1) ≤ (h + 4) :=
                (show ((q + 1) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.1 hyp.2.2.2.2.1)) 2 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (atVar r) (atVar q) (right (left rfl))) (left (right (right (left rfl))))) (cat (cat (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (atVar r) (right (left rfl))) (left (left (right (right rfl))))) (atConst 3) (left (left (left (left rfl))))))))
              let v21 := ((h + 4) - ((q + 1) + 1))
              have h22 : ((((q + 1) + 1) + v21) = (h + 4)) := rejoin p20
              have p23 : (((q + 1) + 1) + 1) ≤ (z + 3) :=
                (show (((q + 1) + 1) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs7 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p24 : ((r + 3) + 1) ≤ (h + 4) :=
                (show ((r + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
              let v25 := ((h + 4) - ((r + 3) + 1))
              have h26 : ((((r + 3) + 1) + v25) = (h + 4)) := rejoin p24
              have p27 : ((v + 4) + 1) ≤ (((r + 3) + 1) + 1) :=
                (show ((v + 4) + 1) ≤ (((r + 3) + 1) + 1) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs11) 1 (cat (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 2) (left (left rfl))))))
              have p28 : p ≤ y :=
                (show p ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p29 : p ≤ h :=
                (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v30 := (h - p)
              have h31 : ((p + v30) = h) := rejoin p29
              have p32 : q ≤ z :=
                (show q ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add hs7 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar q) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p33 : q ≤ h :=
                (show q ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs6)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar q) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v34 := (h - q)
              have h35 : ((q + v34) = h) := rejoin p33
              have p36 : (v + 1) ≤ r :=
                (show (v + 1) ≤ r from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hs11) 0 (cat (cat (atVar r) (atConst 1) (left rfl)) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (atVar r) (atConst 3) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p37 : r ≤ h :=
                (show r ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add (eqL h26) (Nat.zero_le v25))) 0 (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v25) (left (right rfl))) (atConst 0) (left (left rfl))) (left (right (right rfl)))) (cat (cat (atVar r) (cat (cat (atVar h) (atConst 4) (left rfl)) (atVar v25) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
              let v38 := (h - r)
              have h39 : ((r + v38) = h) := rejoin p37
              let y40 : Nat := ((v30 + 3) + ((v34 + 2) + v38))
              have e41 : mingarc l = y40 := by
                unfold mingarc
                exact (ifL p28 (addEq rfl (ifL p32 (addEq rfl (ifR (noLe p36) rfl)))))
              have p42 : (v18 + (v21 + (v25 + 0))) ≤ ((v30 + 3) + ((v34 + 2) + v38)) :=
                (show (v18 + (v21 + (v25 + 0))) ≤ ((v30 + 3) + ((v34 + 2) + v38)) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h39) (Nat.add_le_add (eqL h26) (eqL h22))) (Nat.add_le_add (Nat.add_le_add (eqL h19) bad0) (Nat.add_le_add (eqR h31) (eqR h35)))) 0 (cat (cat (atVar h) (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v25) (left (right rfl))) (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v21) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v18) (left (right rfl))) (cat (cat (cat (atVar v30) (atConst 3) (left rfl)) (cat (cat (atVar v34) (atConst 2) (left rfl)) (atVar v38) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (left (right (right (right rfl)))))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (left (left (right (right (right rfl))))))))))) (cat (cat (cat (cat (atVar r) (atVar v38) (left (right rfl))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left rfl)))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar v18) (cat (atVar v21) (cat (atVar v25) (atConst 0) (left rfl)) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (atVar p) (atVar v30) (left (right rfl))) (cat (atVar q) (atVar v34) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (left (left (left (right (right rfl))))))))) (both (right (right (left (right (right (right (right (right (left rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              have p43 : ((v30 + 3) + ((v34 + 2) + v38)) ≤ (v18 + (v21 + (v25 + 0))) :=
                (show ((v30 + 3) + ((v34 + 2) + v38)) ≤ (v18 + (v21 + (v25 + 0))) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (eqR h26) (Nat.add_le_add (eqL h39) (eqL h35))) (Nat.add_le_add (Nat.add_le_add (eqL h31) bad0) (Nat.add_le_add (eqR h19) (eqR h22)))) 0 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar r) (atVar v38) (left (right rfl))) (cat (atVar q) (atVar v34) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (atVar p) (atVar v30) (left (right rfl))) (cat (cat (atVar v18) (cat (atVar v21) (cat (atVar v25) (atConst 0) (left rfl)) (left (right rfl))) (left (right (right rfl)))) (atConst 1) (left (left (left rfl)))) (left (right (right (right (left rfl)))))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (right (left (left (left (left (left rfl))))))) (both (right (left (left (right (right (right (right (left (left rfl))))))))))) (cat (cat (cat (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v25) (left (right rfl))) (cat (atVar h) (atVar h) (both rfl)) (right (left (left rfl)))) (cat (cat (atVar h) (cat (cat (atVar v30) (atConst 3) (left rfl)) (cat (cat (atVar v34) (atConst 2) (left rfl)) (atVar v38) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v18) (left (right rfl))) (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v21) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (right (right (left (left (left rfl))))))))) (both (right (right (left (right (right (left (right (right (right rfl))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left rfl))))))))))))))
              dsimp only [ranked]
              rw [e5,e10,e13,e16,e41]
              exact Eq.trans (show _ = (v18 + (v21 + (v25 + 0))) from (addEq rfl (ifL hs3 (addEq rfl (ifL p23 (addEq rfl (ifR (noLe p27) rfl))))))) (Nat.le_antisymm p42 p43)
            · intro hs11
              have p12 : (z + 3) ≤ (r + 2) :=
                (show (z + 3) ≤ (r + 2) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.1) 0 (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y13 : Nat := ((r + 2) + 1)
              have e14 : endR l = y13 := by
                unfold endR maxAt
                exact (ifR (noLe hs11) (ifL p12 rfl))
              have p15 : (v + 4) ≤ (s + 3) :=
                (show (v + 4) ≤ (s + 3) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.2.2.2.2) 0 (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar s) (right (left rfl))) (atConst 1) (left (left rfl))))))
              let y16 : Nat := ((s + 3) + 1)
              have e17 : endS l = y16 := by
                unfold endS maxAt
                exact (ifL p15 rfl)
              have p18 : (p + 1) ≤ (h + 4) :=
                (show (p + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 4 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 5) (left (left (left (left rfl))))))))
              let v19 := ((h + 4) - (p + 1))
              have h20 : (((p + 1) + v19) = (h + 4)) := rejoin p18
              have p21 : ((q + 1) + 1) ≤ (h + 4) :=
                (show ((q + 1) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs6)) 3 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 4) (left (left (left (left rfl))))))))
              let v22 := ((h + 4) - ((q + 1) + 1))
              have h23 : ((((q + 1) + 1) + v22) = (h + 4)) := rejoin p21
              have p24 : (((q + 1) + 1) + 1) ≤ (z + 3) :=
                (show (((q + 1) + 1) + 1) ≤ (z + 3) from contra (fun bad0 => (oppose (Nat.add_le_add hs7 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar z) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p25 : ((r + 2) + 1) ≤ (h + 4) :=
                (show ((r + 2) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 1 (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 2) (left (left (left rfl)))))))
              let v26 := ((h + 4) - ((r + 2) + 1))
              have h27 : ((((r + 2) + 1) + v26) = (h + 4)) := rejoin p25
              have p28 : (((r + 2) + 1) + 1) ≤ (v + 4) :=
                (show (((r + 2) + 1) + 1) ≤ (v + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hs11 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (cat (atVar v) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p29 : ((s + 3) + 1) ≤ (h + 4) :=
                (show ((s + 3) + 1) ≤ (h + 4) from contra (fun bad0 => (oppose (Nat.add_le_add hyp.2.2.2.2.2.2.1 bad0) 0 (cat (atVar s) (cat (cat (atVar h) (atConst 4) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (cat (cat (atVar h) (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (left (right rfl))) (atConst 1) (left (left rfl))))))
              let v30 := ((h + 4) - ((s + 3) + 1))
              have h31 : ((((s + 3) + 1) + v30) = (h + 4)) := rejoin p29
              have p32 : p ≤ y :=
                (show p ≤ y from contra (fun bad0 => (oppose (Nat.add_le_add hs3 bad0) 0 (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (cat (atVar y) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar y) (atConst 2) (left rfl)) (atVar p) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p33 : p ≤ h :=
                (show p ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs1)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar p) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar p) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v34 := (h - p)
              have h35 : ((p + v34) = h) := rejoin p33
              have p36 : q ≤ z :=
                (show q ≤ z from contra (fun bad0 => (oppose (Nat.add_le_add hs7 bad0) 0 (cat (cat (cat (atVar q) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (cat (atVar z) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar z) (atConst 3) (left rfl)) (atVar q) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p37 : q ≤ h :=
                (show q ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add bad0 hyp.2.2.2.2.2.2.1) (Nat.add_le_add hyp.2.2.2.2.2.2.2.2.2.2 hs6)) 1 (cat (cat (cat (atVar h) (atConst 1) (left rfl)) (atVar s) (left (right rfl))) (cat (cat (atVar v) (atConst 1) (left rfl)) (cat (cat (atVar q) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (right (left rfl))) (left (right (left (right rfl))))) (cat (cat (cat (atVar q) (atVar h) (right (left rfl))) (cat (atVar s) (cat (atVar v) (atConst 4) (left rfl)) (left (right rfl))) (left (left (right (right rfl))))) (atConst 2) (left (left (left (left rfl))))))))
              let v38 := (h - q)
              have h39 : ((q + v38) = h) := rejoin p37
              have p40 : r ≤ v :=
                (show r ≤ v from contra (fun bad0 => (oppose (Nat.add_le_add hs11 bad0) 0 (cat (cat (cat (atVar r) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (cat (atVar v) (atConst 1) (left rfl)) (left (right rfl))) (cat (cat (cat (atVar v) (atConst 4) (left rfl)) (atVar r) (right (left rfl))) (atConst 1) (left (left rfl))))))
              have p41 : r ≤ h :=
                (show r ≤ h from contra (fun bad0 => (oppose (Nat.add_le_add bad0 (Nat.add_le_add hyp.2.2.2.2.2.2.1 hyp.2.2.2.2.2.1)) 0 (cat (cat (atVar h) (atConst 1) (left rfl)) (cat (atVar s) (atVar r) (right (left rfl))) (left (right (right rfl)))) (cat (cat (atVar r) (cat (atVar h) (atVar s) (left (right rfl))) (right (left (right rfl)))) (atConst 1) (left (left (left rfl)))))))
              let v42 := (h - r)
              have h43 : ((r + v42) = h) := rejoin p41
              let v44 := (h - s)
              have h45 : ((s + v44) = h) := rejoin hyp.2.2.2.2.2.2.1
              let y46 : Nat := ((v34 + 3) + ((v38 + 2) + ((v42 + 1) + v44)))
              have e47 : mingarc l = y46 := by
                unfold mingarc
                exact (ifL p32 (addEq rfl (ifL p36 (addEq rfl (ifL p40 rfl)))))
              have p48 : (v19 + (v22 + (v26 + v30))) ≤ ((v34 + 3) + ((v38 + 2) + ((v42 + 1) + v44))) :=
                (show (v19 + (v22 + (v26 + v30))) ≤ ((v34 + 3) + ((v38 + 2) + ((v42 + 1) + v44))) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h45) (eqL h31)) (Nat.add_le_add (eqL h27) (eqL h23))) (Nat.add_le_add (Nat.add_le_add (eqL h20) bad0) (Nat.add_le_add (eqR h35) (Nat.add_le_add (eqR h39) (eqR h43))))) 0 (cat (cat (cat (atVar h) (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v30) (left (right rfl))) (left (right (right rfl)))) (cat (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v26) (left (right rfl))) (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v22) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (left (right (right (left rfl)))))))) (cat (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v19) (left (right rfl))) (cat (cat (cat (atVar v34) (atConst 3) (left rfl)) (cat (cat (atVar v38) (atConst 2) (left rfl)) (cat (cat (atVar v42) (atConst 1) (left rfl)) (atVar v44) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (left (left (right (right (right (right rfl))))))) (cat (atVar h) (cat (atVar h) (atVar h) (both rfl)) (both rfl)) (right (left (left (left (left (left (left rfl)))))))) (both (right (left (left (left (right (left (left (left (right (right (right (right rfl)))))))))))))) (cat (cat (cat (cat (cat (atVar s) (atVar v44) (left (right rfl))) (cat (atVar h) (atConst 4) (left rfl)) (right (left (left rfl)))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (both (left (left rfl)))) (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar v19) (cat (atVar v22) (cat (atVar v26) (atVar v30) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (atVar p) (atVar v34) (left (right rfl))) (cat (cat (atVar q) (atVar v38) (left (right rfl))) (cat (atVar r) (atVar v42) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (left (right (right rfl))))))) (left (right (right (right (left (left (left (left (right (right (right rfl)))))))))))) (both (right (right (right (left (right (right (right (right (right (right (right (left rfl)))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left rfl)))))))))))))))))
              have p49 : ((v34 + 3) + ((v38 + 2) + ((v42 + 1) + v44))) ≤ (v19 + (v22 + (v26 + v30))) :=
                (show ((v34 + 3) + ((v38 + 2) + ((v42 + 1) + v44))) ≤ (v19 + (v22 + (v26 + v30))) from contra (fun bad0 => (oppose (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (eqR h31) (eqL h45)) (Nat.add_le_add (eqL h43) (eqL h39))) (Nat.add_le_add (Nat.add_le_add (eqL h35) bad0) (Nat.add_le_add (eqR h20) (Nat.add_le_add (eqR h23) (eqR h27))))) 0 (cat (cat (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar s) (atVar v44) (left (right rfl))) (left (right (right rfl)))) (cat (cat (atVar r) (atVar v42) (left (right rfl))) (cat (atVar q) (atVar v38) (left (right rfl))) (right (left (right (left rfl))))) (left (right (right (left (right (right (left rfl)))))))) (cat (cat (cat (atVar p) (atVar v34) (left (right rfl))) (cat (cat (atVar v19) (cat (atVar v22) (cat (atVar v26) (atVar v30) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (atConst 1) (left (left (left (left rfl))))) (left (right (right (right (right (left rfl))))))) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (cat (atVar h) (atConst 4) (left rfl)) (cat (atVar h) (atConst 4) (left rfl)) (both rfl)) (both rfl)) (right (left (left (left (left (left (left rfl)))))))) (both (right (left (left (left (right (right (right (right (right (left (left (left rfl)))))))))))))) (cat (cat (cat (cat (cat (cat (cat (atVar s) (atConst 3) (left rfl)) (atConst 1) (left rfl)) (atVar v30) (left (right rfl))) (atVar h) (right (left (left rfl)))) (cat (atVar h) (atVar h) (both rfl)) (both (left (left rfl)))) (cat (cat (atVar h) (cat (cat (atVar v34) (atConst 3) (left rfl)) (cat (cat (atVar v38) (atConst 2) (left rfl)) (cat (cat (atVar v42) (atConst 1) (left rfl)) (atVar v44) (left (right rfl))) (left (right (right rfl)))) (left (right (right (right rfl))))) (left (right (right (right (right rfl)))))) (cat (cat (cat (atVar p) (atConst 1) (left rfl)) (atVar v19) (left (right rfl))) (cat (cat (cat (cat (atVar q) (atConst 1) (left rfl)) (atConst 1) (left rfl)) (atVar v22) (left (right rfl))) (cat (cat (cat (atVar r) (atConst 2) (left rfl)) (atConst 1) (left rfl)) (atVar v26) (left (right rfl))) (left (right (left (right rfl))))) (left (right (right (left (right (right rfl))))))) (left (right (right (right (right (right (right (left (left (left (left rfl)))))))))))) (both (right (right (right (left (right (right (right (left (right (right (right (right rfl)))))))))))))) (atConst 1) (left (left (left (left (left (left (left (left (left (left (left (left (left rfl)))))))))))))))))
              dsimp only [ranked]
              rw [e5,e10,e14,e17,e47]
              exact Eq.trans (show _ = (v19 + (v22 + (v26 + v30))) from (addEq rfl (ifL hs3 (addEq rfl (ifL p24 (addEq rfl (ifL p28 rfl))))))) (Nat.le_antisymm p48 p49)

#print axioms ranking

end WidthFive
