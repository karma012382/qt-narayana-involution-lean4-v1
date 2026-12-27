import WidthSix.Cone0
import WidthSix.Cone1
import WidthSix.Cone2
import WidthSix.Cone3
import WidthSix.Cone4
import WidthSix.Cone5
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Lin

theorem allBack (r : Row) (h : r ∈ rows) : Back r := by
  rcases mcons h with e | h
  · rw [e]; exact back0
  rcases mcons h with e | h
  · rw [e]; exact back1
  rcases mcons h with e | h
  · rw [e]; exact back2
  rcases mcons h with e | h
  · rw [e]; exact back3
  rcases mcons h with e | h
  · rw [e]; exact back4
  rcases mcons h with e | h
  · rw [e]; exact back5
  rcases mcons h with e | h
  · rw [e]; exact back6
  rcases mcons h with e | h
  · rw [e]; exact back7
  rcases mcons h with e | h
  · rw [e]; exact back8
  rcases mcons h with e | h
  · rw [e]; exact back9
  rcases mcons h with e | h
  · rw [e]; exact back10
  rcases mcons h with e | h
  · rw [e]; exact back11
  rcases mcons h with e | h
  · rw [e]; exact back12
  rcases mcons h with e | h
  · rw [e]; exact back13
  rcases mcons h with e | h
  · rw [e]; exact back14
  rcases mcons h with e | h
  · rw [e]; exact back15
  rcases mcons h with e | h
  · rw [e]; exact back16
  rcases mcons h with e | h
  · rw [e]; exact back17
  rcases mcons h with e | h
  · rw [e]; exact back18
  rcases mcons h with e | h
  · rw [e]; exact back19
  rcases mcons h with e | h
  · rw [e]; exact back20
  rcases mcons h with e | h
  · rw [e]; exact back21
  rcases mcons h with e | h
  · rw [e]; exact back22
  rcases mcons h with e | h
  · rw [e]; exact back23
  rcases mcons h with e | h
  · rw [e]; exact back24
  rcases mcons h with e | h
  · rw [e]; exact back25
  rcases mcons h with e | h
  · rw [e]; exact back26
  rcases mcons h with e | h
  · rw [e]; exact back27
  rcases mcons h with e | h
  · rw [e]; exact back28
  rcases mcons h with e | h
  · rw [e]; exact back29
  rcases mcons h with e | h
  · rw [e]; exact back30
  rcases mcons h with e | h
  · rw [e]; exact back31
  rcases mcons h with e | h
  · rw [e]; exact back32
  rcases mcons h with e | h
  · rw [e]; exact back33
  rcases mcons h with e | h
  · rw [e]; exact back34
  rcases mcons h with e | h
  · rw [e]; exact back35
  rcases mcons h with e | h
  · rw [e]; exact back36
  rcases mcons h with e | h
  · rw [e]; exact back37
  rcases mcons h with e | h
  · rw [e]; exact back38
  rcases mcons h with e | h
  · rw [e]; exact back39
  rcases mcons h with e | h
  · rw [e]; exact back40
  rcases mcons h with e | h
  · rw [e]; exact back41
  cases h

theorem everyBack {z : State} (h : OK z) (q : rest z = true) : Rel (decode z) z := by
  have b := allBack _ h.1.1 z.v h.2.1 q
  have u : point z.x.r z.v = z :=
    congrArg (fun s => State.mk (Atom.mk z.x.r s) z.v) (atRest h q).symm
  rw [u] at b
  exact b

theorem everyFront (s : Box) (g : Good s) : Front s := by
  obtain ⟨x1,x2,x3,x4,p1,p2,p3,p4,p5,d1,stepTwo,d3,d4,d5⟩ := g
  by_cases h21 : s.x2 < s.p1
  · by_cases h31 : s.x3 < s.p1
    · by_cases h41 : s.x4 < s.p1
      · by_cases h51 : s.x5 < s.p1
        · have a0 : (pos0 (diff0 s)).x1 = s.x1 := rfl
          have a1 : (pos0 (diff0 s)).x2 = s.x2 := move x1 a0
          have a2 : (pos0 (diff0 s)).x3 = s.x3 := move x2 a1
          have a3 : (pos0 (diff0 s)).x4 = s.x4 := move x3 a2
          have a4 : (pos0 (diff0 s)).x5 = s.x5 := move x4 a3
          have a5 : (pos0 (diff0 s)).p1 = s.p1 := move1 h51 a4
          have a6 : (pos0 (diff0 s)).p2 = s.p2 := move p1 a5
          have a7 : (pos0 (diff0 s)).p3 = s.p3 := move p2 a6
          have a8 : (pos0 (diff0 s)).p4 = s.p4 := move p3 a7
          have a9 : (pos0 (diff0 s)).p5 = s.p5 := move p4 a8
          have a10 : (pos0 (diff0 s)).h = s.h := move p5 a9
          have e : pos0 (diff0 s) = s := boxEq a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
          have q := frontOf (profile0 (diff0 s))
          rw [e] at q
          exact q
        · by_cases h52 : s.x5 < s.p2
          · have a0 : (pos1 (diff1 s)).x1 = s.x1 := rfl
            have a1 : (pos1 (diff1 s)).x2 = s.x2 := move x1 a0
            have a2 : (pos1 (diff1 s)).x3 = s.x3 := move x2 a1
            have a3 : (pos1 (diff1 s)).x4 = s.x4 := move x3 a2
            have a4 : (pos1 (diff1 s)).p1 = s.p1 := move1 h41 a3
            have a5 : (pos1 (diff1 s)).x5 = s.x5 := move (Nat.le_of_not_lt h51) a4
            have a6 : (pos1 (diff1 s)).p2 = s.p2 := move1 h52 a5
            have a7 : (pos1 (diff1 s)).p3 = s.p3 := move p2 a6
            have a8 : (pos1 (diff1 s)).p4 = s.p4 := move p3 a7
            have a9 : (pos1 (diff1 s)).p5 = s.p5 := move p4 a8
            have a10 : (pos1 (diff1 s)).h = s.h := move p5 a9
            have e : pos1 (diff1 s) = s := boxEq a0 a1 a2 a3 a5 a4 a6 a7 a8 a9 a10
            have q := frontOf (profile1 (diff1 s))
            rw [e] at q
            exact q
          · by_cases h53 : s.x5 < s.p3
            · have a0 : (pos2 (diff2 s)).x1 = s.x1 := rfl
              have a1 : (pos2 (diff2 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos2 (diff2 s)).x3 = s.x3 := move x2 a1
              have a3 : (pos2 (diff2 s)).x4 = s.x4 := move x3 a2
              have a4 : (pos2 (diff2 s)).p1 = s.p1 := move1 h41 a3
              have a5 : (pos2 (diff2 s)).p2 = s.p2 := move p1 a4
              have a6 : (pos2 (diff2 s)).x5 = s.x5 := move (Nat.le_of_not_lt h52) a5
              have a7 : (pos2 (diff2 s)).p3 = s.p3 := move1 h53 a6
              have a8 : (pos2 (diff2 s)).p4 = s.p4 := move p3 a7
              have a9 : (pos2 (diff2 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos2 (diff2 s)).h = s.h := move p5 a9
              have e : pos2 (diff2 s) = s := boxEq a0 a1 a2 a3 a6 a4 a5 a7 a8 a9 a10
              have q := frontOf (profile2 (diff2 s))
              rw [e] at q
              exact q
            · by_cases h54 : s.x5 < s.p4
              · have a0 : (pos3 (diff3 s)).x1 = s.x1 := rfl
                have a1 : (pos3 (diff3 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos3 (diff3 s)).x3 = s.x3 := move x2 a1
                have a3 : (pos3 (diff3 s)).x4 = s.x4 := move x3 a2
                have a4 : (pos3 (diff3 s)).p1 = s.p1 := move1 h41 a3
                have a5 : (pos3 (diff3 s)).p2 = s.p2 := move p1 a4
                have a6 : (pos3 (diff3 s)).p3 = s.p3 := move p2 a5
                have a7 : (pos3 (diff3 s)).x5 = s.x5 := move (Nat.le_of_not_lt h53) a6
                have a8 : (pos3 (diff3 s)).p4 = s.p4 := move1 h54 a7
                have a9 : (pos3 (diff3 s)).p5 = s.p5 := move p4 a8
                have a10 : (pos3 (diff3 s)).h = s.h := move p5 a9
                have e : pos3 (diff3 s) = s := boxEq a0 a1 a2 a3 a7 a4 a5 a6 a8 a9 a10
                have q := frontOf (profile3 (diff3 s))
                rw [e] at q
                exact q
              · have a0 : (pos4 (diff4 s)).x1 = s.x1 := rfl
                have a1 : (pos4 (diff4 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos4 (diff4 s)).x3 = s.x3 := move x2 a1
                have a3 : (pos4 (diff4 s)).x4 = s.x4 := move x3 a2
                have a4 : (pos4 (diff4 s)).p1 = s.p1 := move1 h41 a3
                have a5 : (pos4 (diff4 s)).p2 = s.p2 := move p1 a4
                have a6 : (pos4 (diff4 s)).p3 = s.p3 := move p2 a5
                have a7 : (pos4 (diff4 s)).p4 = s.p4 := move p3 a6
                have a8 : (pos4 (diff4 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
                have a9 : (pos4 (diff4 s)).p5 = s.p5 := move1 d5 a8
                have a10 : (pos4 (diff4 s)).h = s.h := move p5 a9
                have e : pos4 (diff4 s) = s := boxEq a0 a1 a2 a3 a8 a4 a5 a6 a7 a9 a10
                have q := frontOf (profile4 (diff4 s))
                rw [e] at q
                exact q
      · by_cases h42 : s.x4 < s.p2
        · by_cases h52 : s.x5 < s.p2
          · have a0 : (pos5 (diff5 s)).x1 = s.x1 := rfl
            have a1 : (pos5 (diff5 s)).x2 = s.x2 := move x1 a0
            have a2 : (pos5 (diff5 s)).x3 = s.x3 := move x2 a1
            have a3 : (pos5 (diff5 s)).p1 = s.p1 := move1 h31 a2
            have a4 : (pos5 (diff5 s)).x4 = s.x4 := move (Nat.le_of_not_lt h41) a3
            have a5 : (pos5 (diff5 s)).x5 = s.x5 := move x4 a4
            have a6 : (pos5 (diff5 s)).p2 = s.p2 := move1 h52 a5
            have a7 : (pos5 (diff5 s)).p3 = s.p3 := move p2 a6
            have a8 : (pos5 (diff5 s)).p4 = s.p4 := move p3 a7
            have a9 : (pos5 (diff5 s)).p5 = s.p5 := move p4 a8
            have a10 : (pos5 (diff5 s)).h = s.h := move p5 a9
            have e : pos5 (diff5 s) = s := boxEq a0 a1 a2 a4 a5 a3 a6 a7 a8 a9 a10
            have q := frontOf (profile5 (diff5 s))
            rw [e] at q
            exact q
          · by_cases h53 : s.x5 < s.p3
            · have a0 : (pos6 (diff6 s)).x1 = s.x1 := rfl
              have a1 : (pos6 (diff6 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos6 (diff6 s)).x3 = s.x3 := move x2 a1
              have a3 : (pos6 (diff6 s)).p1 = s.p1 := move1 h31 a2
              have a4 : (pos6 (diff6 s)).x4 = s.x4 := move (Nat.le_of_not_lt h41) a3
              have a5 : (pos6 (diff6 s)).p2 = s.p2 := move1 h42 a4
              have a6 : (pos6 (diff6 s)).x5 = s.x5 := move (Nat.le_of_not_lt h52) a5
              have a7 : (pos6 (diff6 s)).p3 = s.p3 := move1 h53 a6
              have a8 : (pos6 (diff6 s)).p4 = s.p4 := move p3 a7
              have a9 : (pos6 (diff6 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos6 (diff6 s)).h = s.h := move p5 a9
              have e : pos6 (diff6 s) = s := boxEq a0 a1 a2 a4 a6 a3 a5 a7 a8 a9 a10
              have q := frontOf (profile6 (diff6 s))
              rw [e] at q
              exact q
            · by_cases h54 : s.x5 < s.p4
              · have a0 : (pos7 (diff7 s)).x1 = s.x1 := rfl
                have a1 : (pos7 (diff7 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos7 (diff7 s)).x3 = s.x3 := move x2 a1
                have a3 : (pos7 (diff7 s)).p1 = s.p1 := move1 h31 a2
                have a4 : (pos7 (diff7 s)).x4 = s.x4 := move (Nat.le_of_not_lt h41) a3
                have a5 : (pos7 (diff7 s)).p2 = s.p2 := move1 h42 a4
                have a6 : (pos7 (diff7 s)).p3 = s.p3 := move p2 a5
                have a7 : (pos7 (diff7 s)).x5 = s.x5 := move (Nat.le_of_not_lt h53) a6
                have a8 : (pos7 (diff7 s)).p4 = s.p4 := move1 h54 a7
                have a9 : (pos7 (diff7 s)).p5 = s.p5 := move p4 a8
                have a10 : (pos7 (diff7 s)).h = s.h := move p5 a9
                have e : pos7 (diff7 s) = s := boxEq a0 a1 a2 a4 a7 a3 a5 a6 a8 a9 a10
                have q := frontOf (profile7 (diff7 s))
                rw [e] at q
                exact q
              · have a0 : (pos8 (diff8 s)).x1 = s.x1 := rfl
                have a1 : (pos8 (diff8 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos8 (diff8 s)).x3 = s.x3 := move x2 a1
                have a3 : (pos8 (diff8 s)).p1 = s.p1 := move1 h31 a2
                have a4 : (pos8 (diff8 s)).x4 = s.x4 := move (Nat.le_of_not_lt h41) a3
                have a5 : (pos8 (diff8 s)).p2 = s.p2 := move1 h42 a4
                have a6 : (pos8 (diff8 s)).p3 = s.p3 := move p2 a5
                have a7 : (pos8 (diff8 s)).p4 = s.p4 := move p3 a6
                have a8 : (pos8 (diff8 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
                have a9 : (pos8 (diff8 s)).p5 = s.p5 := move1 d5 a8
                have a10 : (pos8 (diff8 s)).h = s.h := move p5 a9
                have e : pos8 (diff8 s) = s := boxEq a0 a1 a2 a4 a8 a3 a5 a6 a7 a9 a10
                have q := frontOf (profile8 (diff8 s))
                rw [e] at q
                exact q
        · by_cases h43 : s.x4 < s.p3
          · by_cases h53 : s.x5 < s.p3
            · have a0 : (pos9 (diff9 s)).x1 = s.x1 := rfl
              have a1 : (pos9 (diff9 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos9 (diff9 s)).x3 = s.x3 := move x2 a1
              have a3 : (pos9 (diff9 s)).p1 = s.p1 := move1 h31 a2
              have a4 : (pos9 (diff9 s)).p2 = s.p2 := move p1 a3
              have a5 : (pos9 (diff9 s)).x4 = s.x4 := move (Nat.le_of_not_lt h42) a4
              have a6 : (pos9 (diff9 s)).x5 = s.x5 := move x4 a5
              have a7 : (pos9 (diff9 s)).p3 = s.p3 := move1 h53 a6
              have a8 : (pos9 (diff9 s)).p4 = s.p4 := move p3 a7
              have a9 : (pos9 (diff9 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos9 (diff9 s)).h = s.h := move p5 a9
              have e : pos9 (diff9 s) = s := boxEq a0 a1 a2 a5 a6 a3 a4 a7 a8 a9 a10
              have q := frontOf (profile9 (diff9 s))
              rw [e] at q
              exact q
            · by_cases h54 : s.x5 < s.p4
              · have a0 : (pos10 (diff10 s)).x1 = s.x1 := rfl
                have a1 : (pos10 (diff10 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos10 (diff10 s)).x3 = s.x3 := move x2 a1
                have a3 : (pos10 (diff10 s)).p1 = s.p1 := move1 h31 a2
                have a4 : (pos10 (diff10 s)).p2 = s.p2 := move p1 a3
                have a5 : (pos10 (diff10 s)).x4 = s.x4 := move (Nat.le_of_not_lt h42) a4
                have a6 : (pos10 (diff10 s)).p3 = s.p3 := move1 h43 a5
                have a7 : (pos10 (diff10 s)).x5 = s.x5 := move (Nat.le_of_not_lt h53) a6
                have a8 : (pos10 (diff10 s)).p4 = s.p4 := move1 h54 a7
                have a9 : (pos10 (diff10 s)).p5 = s.p5 := move p4 a8
                have a10 : (pos10 (diff10 s)).h = s.h := move p5 a9
                have e : pos10 (diff10 s) = s := boxEq a0 a1 a2 a5 a7 a3 a4 a6 a8 a9 a10
                have q := frontOf (profile10 (diff10 s))
                rw [e] at q
                exact q
              · have a0 : (pos11 (diff11 s)).x1 = s.x1 := rfl
                have a1 : (pos11 (diff11 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos11 (diff11 s)).x3 = s.x3 := move x2 a1
                have a3 : (pos11 (diff11 s)).p1 = s.p1 := move1 h31 a2
                have a4 : (pos11 (diff11 s)).p2 = s.p2 := move p1 a3
                have a5 : (pos11 (diff11 s)).x4 = s.x4 := move (Nat.le_of_not_lt h42) a4
                have a6 : (pos11 (diff11 s)).p3 = s.p3 := move1 h43 a5
                have a7 : (pos11 (diff11 s)).p4 = s.p4 := move p3 a6
                have a8 : (pos11 (diff11 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
                have a9 : (pos11 (diff11 s)).p5 = s.p5 := move1 d5 a8
                have a10 : (pos11 (diff11 s)).h = s.h := move p5 a9
                have e : pos11 (diff11 s) = s := boxEq a0 a1 a2 a5 a8 a3 a4 a6 a7 a9 a10
                have q := frontOf (profile11 (diff11 s))
                rw [e] at q
                exact q
          · by_cases h54 : s.x5 < s.p4
            · have a0 : (pos12 (diff12 s)).x1 = s.x1 := rfl
              have a1 : (pos12 (diff12 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos12 (diff12 s)).x3 = s.x3 := move x2 a1
              have a3 : (pos12 (diff12 s)).p1 = s.p1 := move1 h31 a2
              have a4 : (pos12 (diff12 s)).p2 = s.p2 := move p1 a3
              have a5 : (pos12 (diff12 s)).p3 = s.p3 := move p2 a4
              have a6 : (pos12 (diff12 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
              have a7 : (pos12 (diff12 s)).x5 = s.x5 := move x4 a6
              have a8 : (pos12 (diff12 s)).p4 = s.p4 := move1 h54 a7
              have a9 : (pos12 (diff12 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos12 (diff12 s)).h = s.h := move p5 a9
              have e : pos12 (diff12 s) = s := boxEq a0 a1 a2 a6 a7 a3 a4 a5 a8 a9 a10
              have q := frontOf (profile12 (diff12 s))
              rw [e] at q
              exact q
            · have a0 : (pos13 (diff13 s)).x1 = s.x1 := rfl
              have a1 : (pos13 (diff13 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos13 (diff13 s)).x3 = s.x3 := move x2 a1
              have a3 : (pos13 (diff13 s)).p1 = s.p1 := move1 h31 a2
              have a4 : (pos13 (diff13 s)).p2 = s.p2 := move p1 a3
              have a5 : (pos13 (diff13 s)).p3 = s.p3 := move p2 a4
              have a6 : (pos13 (diff13 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
              have a7 : (pos13 (diff13 s)).p4 = s.p4 := move1 d4 a6
              have a8 : (pos13 (diff13 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
              have a9 : (pos13 (diff13 s)).p5 = s.p5 := move1 d5 a8
              have a10 : (pos13 (diff13 s)).h = s.h := move p5 a9
              have e : pos13 (diff13 s) = s := boxEq a0 a1 a2 a6 a8 a3 a4 a5 a7 a9 a10
              have q := frontOf (profile13 (diff13 s))
              rw [e] at q
              exact q
    · by_cases h32 : s.x3 < s.p2
      · by_cases h42 : s.x4 < s.p2
        · by_cases h52 : s.x5 < s.p2
          · have a0 : (pos14 (diff14 s)).x1 = s.x1 := rfl
            have a1 : (pos14 (diff14 s)).x2 = s.x2 := move x1 a0
            have a2 : (pos14 (diff14 s)).p1 = s.p1 := move1 h21 a1
            have a3 : (pos14 (diff14 s)).x3 = s.x3 := move (Nat.le_of_not_lt h31) a2
            have a4 : (pos14 (diff14 s)).x4 = s.x4 := move x3 a3
            have a5 : (pos14 (diff14 s)).x5 = s.x5 := move x4 a4
            have a6 : (pos14 (diff14 s)).p2 = s.p2 := move1 h52 a5
            have a7 : (pos14 (diff14 s)).p3 = s.p3 := move p2 a6
            have a8 : (pos14 (diff14 s)).p4 = s.p4 := move p3 a7
            have a9 : (pos14 (diff14 s)).p5 = s.p5 := move p4 a8
            have a10 : (pos14 (diff14 s)).h = s.h := move p5 a9
            have e : pos14 (diff14 s) = s := boxEq a0 a1 a3 a4 a5 a2 a6 a7 a8 a9 a10
            have q := frontOf (profile14 (diff14 s))
            rw [e] at q
            exact q
          · by_cases h53 : s.x5 < s.p3
            · have a0 : (pos15 (diff15 s)).x1 = s.x1 := rfl
              have a1 : (pos15 (diff15 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos15 (diff15 s)).p1 = s.p1 := move1 h21 a1
              have a3 : (pos15 (diff15 s)).x3 = s.x3 := move (Nat.le_of_not_lt h31) a2
              have a4 : (pos15 (diff15 s)).x4 = s.x4 := move x3 a3
              have a5 : (pos15 (diff15 s)).p2 = s.p2 := move1 h42 a4
              have a6 : (pos15 (diff15 s)).x5 = s.x5 := move (Nat.le_of_not_lt h52) a5
              have a7 : (pos15 (diff15 s)).p3 = s.p3 := move1 h53 a6
              have a8 : (pos15 (diff15 s)).p4 = s.p4 := move p3 a7
              have a9 : (pos15 (diff15 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos15 (diff15 s)).h = s.h := move p5 a9
              have e : pos15 (diff15 s) = s := boxEq a0 a1 a3 a4 a6 a2 a5 a7 a8 a9 a10
              have q := frontOf (profile15 (diff15 s))
              rw [e] at q
              exact q
            · by_cases h54 : s.x5 < s.p4
              · have a0 : (pos16 (diff16 s)).x1 = s.x1 := rfl
                have a1 : (pos16 (diff16 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos16 (diff16 s)).p1 = s.p1 := move1 h21 a1
                have a3 : (pos16 (diff16 s)).x3 = s.x3 := move (Nat.le_of_not_lt h31) a2
                have a4 : (pos16 (diff16 s)).x4 = s.x4 := move x3 a3
                have a5 : (pos16 (diff16 s)).p2 = s.p2 := move1 h42 a4
                have a6 : (pos16 (diff16 s)).p3 = s.p3 := move p2 a5
                have a7 : (pos16 (diff16 s)).x5 = s.x5 := move (Nat.le_of_not_lt h53) a6
                have a8 : (pos16 (diff16 s)).p4 = s.p4 := move1 h54 a7
                have a9 : (pos16 (diff16 s)).p5 = s.p5 := move p4 a8
                have a10 : (pos16 (diff16 s)).h = s.h := move p5 a9
                have e : pos16 (diff16 s) = s := boxEq a0 a1 a3 a4 a7 a2 a5 a6 a8 a9 a10
                have q := frontOf (profile16 (diff16 s))
                rw [e] at q
                exact q
              · have a0 : (pos17 (diff17 s)).x1 = s.x1 := rfl
                have a1 : (pos17 (diff17 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos17 (diff17 s)).p1 = s.p1 := move1 h21 a1
                have a3 : (pos17 (diff17 s)).x3 = s.x3 := move (Nat.le_of_not_lt h31) a2
                have a4 : (pos17 (diff17 s)).x4 = s.x4 := move x3 a3
                have a5 : (pos17 (diff17 s)).p2 = s.p2 := move1 h42 a4
                have a6 : (pos17 (diff17 s)).p3 = s.p3 := move p2 a5
                have a7 : (pos17 (diff17 s)).p4 = s.p4 := move p3 a6
                have a8 : (pos17 (diff17 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
                have a9 : (pos17 (diff17 s)).p5 = s.p5 := move1 d5 a8
                have a10 : (pos17 (diff17 s)).h = s.h := move p5 a9
                have e : pos17 (diff17 s) = s := boxEq a0 a1 a3 a4 a8 a2 a5 a6 a7 a9 a10
                have q := frontOf (profile17 (diff17 s))
                rw [e] at q
                exact q
        · by_cases h43 : s.x4 < s.p3
          · by_cases h53 : s.x5 < s.p3
            · have a0 : (pos18 (diff18 s)).x1 = s.x1 := rfl
              have a1 : (pos18 (diff18 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos18 (diff18 s)).p1 = s.p1 := move1 h21 a1
              have a3 : (pos18 (diff18 s)).x3 = s.x3 := move (Nat.le_of_not_lt h31) a2
              have a4 : (pos18 (diff18 s)).p2 = s.p2 := move1 h32 a3
              have a5 : (pos18 (diff18 s)).x4 = s.x4 := move (Nat.le_of_not_lt h42) a4
              have a6 : (pos18 (diff18 s)).x5 = s.x5 := move x4 a5
              have a7 : (pos18 (diff18 s)).p3 = s.p3 := move1 h53 a6
              have a8 : (pos18 (diff18 s)).p4 = s.p4 := move p3 a7
              have a9 : (pos18 (diff18 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos18 (diff18 s)).h = s.h := move p5 a9
              have e : pos18 (diff18 s) = s := boxEq a0 a1 a3 a5 a6 a2 a4 a7 a8 a9 a10
              have q := frontOf (profile18 (diff18 s))
              rw [e] at q
              exact q
            · by_cases h54 : s.x5 < s.p4
              · have a0 : (pos19 (diff19 s)).x1 = s.x1 := rfl
                have a1 : (pos19 (diff19 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos19 (diff19 s)).p1 = s.p1 := move1 h21 a1
                have a3 : (pos19 (diff19 s)).x3 = s.x3 := move (Nat.le_of_not_lt h31) a2
                have a4 : (pos19 (diff19 s)).p2 = s.p2 := move1 h32 a3
                have a5 : (pos19 (diff19 s)).x4 = s.x4 := move (Nat.le_of_not_lt h42) a4
                have a6 : (pos19 (diff19 s)).p3 = s.p3 := move1 h43 a5
                have a7 : (pos19 (diff19 s)).x5 = s.x5 := move (Nat.le_of_not_lt h53) a6
                have a8 : (pos19 (diff19 s)).p4 = s.p4 := move1 h54 a7
                have a9 : (pos19 (diff19 s)).p5 = s.p5 := move p4 a8
                have a10 : (pos19 (diff19 s)).h = s.h := move p5 a9
                have e : pos19 (diff19 s) = s := boxEq a0 a1 a3 a5 a7 a2 a4 a6 a8 a9 a10
                have q := frontOf (profile19 (diff19 s))
                rw [e] at q
                exact q
              · have a0 : (pos20 (diff20 s)).x1 = s.x1 := rfl
                have a1 : (pos20 (diff20 s)).x2 = s.x2 := move x1 a0
                have a2 : (pos20 (diff20 s)).p1 = s.p1 := move1 h21 a1
                have a3 : (pos20 (diff20 s)).x3 = s.x3 := move (Nat.le_of_not_lt h31) a2
                have a4 : (pos20 (diff20 s)).p2 = s.p2 := move1 h32 a3
                have a5 : (pos20 (diff20 s)).x4 = s.x4 := move (Nat.le_of_not_lt h42) a4
                have a6 : (pos20 (diff20 s)).p3 = s.p3 := move1 h43 a5
                have a7 : (pos20 (diff20 s)).p4 = s.p4 := move p3 a6
                have a8 : (pos20 (diff20 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
                have a9 : (pos20 (diff20 s)).p5 = s.p5 := move1 d5 a8
                have a10 : (pos20 (diff20 s)).h = s.h := move p5 a9
                have e : pos20 (diff20 s) = s := boxEq a0 a1 a3 a5 a8 a2 a4 a6 a7 a9 a10
                have q := frontOf (profile20 (diff20 s))
                rw [e] at q
                exact q
          · by_cases h54 : s.x5 < s.p4
            · have a0 : (pos21 (diff21 s)).x1 = s.x1 := rfl
              have a1 : (pos21 (diff21 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos21 (diff21 s)).p1 = s.p1 := move1 h21 a1
              have a3 : (pos21 (diff21 s)).x3 = s.x3 := move (Nat.le_of_not_lt h31) a2
              have a4 : (pos21 (diff21 s)).p2 = s.p2 := move1 h32 a3
              have a5 : (pos21 (diff21 s)).p3 = s.p3 := move p2 a4
              have a6 : (pos21 (diff21 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
              have a7 : (pos21 (diff21 s)).x5 = s.x5 := move x4 a6
              have a8 : (pos21 (diff21 s)).p4 = s.p4 := move1 h54 a7
              have a9 : (pos21 (diff21 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos21 (diff21 s)).h = s.h := move p5 a9
              have e : pos21 (diff21 s) = s := boxEq a0 a1 a3 a6 a7 a2 a4 a5 a8 a9 a10
              have q := frontOf (profile21 (diff21 s))
              rw [e] at q
              exact q
            · have a0 : (pos22 (diff22 s)).x1 = s.x1 := rfl
              have a1 : (pos22 (diff22 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos22 (diff22 s)).p1 = s.p1 := move1 h21 a1
              have a3 : (pos22 (diff22 s)).x3 = s.x3 := move (Nat.le_of_not_lt h31) a2
              have a4 : (pos22 (diff22 s)).p2 = s.p2 := move1 h32 a3
              have a5 : (pos22 (diff22 s)).p3 = s.p3 := move p2 a4
              have a6 : (pos22 (diff22 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
              have a7 : (pos22 (diff22 s)).p4 = s.p4 := move1 d4 a6
              have a8 : (pos22 (diff22 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
              have a9 : (pos22 (diff22 s)).p5 = s.p5 := move1 d5 a8
              have a10 : (pos22 (diff22 s)).h = s.h := move p5 a9
              have e : pos22 (diff22 s) = s := boxEq a0 a1 a3 a6 a8 a2 a4 a5 a7 a9 a10
              have q := frontOf (profile22 (diff22 s))
              rw [e] at q
              exact q
      · by_cases h43 : s.x4 < s.p3
        · by_cases h53 : s.x5 < s.p3
          · have a0 : (pos23 (diff23 s)).x1 = s.x1 := rfl
            have a1 : (pos23 (diff23 s)).x2 = s.x2 := move x1 a0
            have a2 : (pos23 (diff23 s)).p1 = s.p1 := move1 h21 a1
            have a3 : (pos23 (diff23 s)).p2 = s.p2 := move p1 a2
            have a4 : (pos23 (diff23 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
            have a5 : (pos23 (diff23 s)).x4 = s.x4 := move x3 a4
            have a6 : (pos23 (diff23 s)).x5 = s.x5 := move x4 a5
            have a7 : (pos23 (diff23 s)).p3 = s.p3 := move1 h53 a6
            have a8 : (pos23 (diff23 s)).p4 = s.p4 := move p3 a7
            have a9 : (pos23 (diff23 s)).p5 = s.p5 := move p4 a8
            have a10 : (pos23 (diff23 s)).h = s.h := move p5 a9
            have e : pos23 (diff23 s) = s := boxEq a0 a1 a4 a5 a6 a2 a3 a7 a8 a9 a10
            have q := frontOf (profile23 (diff23 s))
            rw [e] at q
            exact q
          · by_cases h54 : s.x5 < s.p4
            · have a0 : (pos24 (diff24 s)).x1 = s.x1 := rfl
              have a1 : (pos24 (diff24 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos24 (diff24 s)).p1 = s.p1 := move1 h21 a1
              have a3 : (pos24 (diff24 s)).p2 = s.p2 := move p1 a2
              have a4 : (pos24 (diff24 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
              have a5 : (pos24 (diff24 s)).x4 = s.x4 := move x3 a4
              have a6 : (pos24 (diff24 s)).p3 = s.p3 := move1 h43 a5
              have a7 : (pos24 (diff24 s)).x5 = s.x5 := move (Nat.le_of_not_lt h53) a6
              have a8 : (pos24 (diff24 s)).p4 = s.p4 := move1 h54 a7
              have a9 : (pos24 (diff24 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos24 (diff24 s)).h = s.h := move p5 a9
              have e : pos24 (diff24 s) = s := boxEq a0 a1 a4 a5 a7 a2 a3 a6 a8 a9 a10
              have q := frontOf (profile24 (diff24 s))
              rw [e] at q
              exact q
            · have a0 : (pos25 (diff25 s)).x1 = s.x1 := rfl
              have a1 : (pos25 (diff25 s)).x2 = s.x2 := move x1 a0
              have a2 : (pos25 (diff25 s)).p1 = s.p1 := move1 h21 a1
              have a3 : (pos25 (diff25 s)).p2 = s.p2 := move p1 a2
              have a4 : (pos25 (diff25 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
              have a5 : (pos25 (diff25 s)).x4 = s.x4 := move x3 a4
              have a6 : (pos25 (diff25 s)).p3 = s.p3 := move1 h43 a5
              have a7 : (pos25 (diff25 s)).p4 = s.p4 := move p3 a6
              have a8 : (pos25 (diff25 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
              have a9 : (pos25 (diff25 s)).p5 = s.p5 := move1 d5 a8
              have a10 : (pos25 (diff25 s)).h = s.h := move p5 a9
              have e : pos25 (diff25 s) = s := boxEq a0 a1 a4 a5 a8 a2 a3 a6 a7 a9 a10
              have q := frontOf (profile25 (diff25 s))
              rw [e] at q
              exact q
        · by_cases h54 : s.x5 < s.p4
          · have a0 : (pos26 (diff26 s)).x1 = s.x1 := rfl
            have a1 : (pos26 (diff26 s)).x2 = s.x2 := move x1 a0
            have a2 : (pos26 (diff26 s)).p1 = s.p1 := move1 h21 a1
            have a3 : (pos26 (diff26 s)).p2 = s.p2 := move p1 a2
            have a4 : (pos26 (diff26 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
            have a5 : (pos26 (diff26 s)).p3 = s.p3 := move1 d3 a4
            have a6 : (pos26 (diff26 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
            have a7 : (pos26 (diff26 s)).x5 = s.x5 := move x4 a6
            have a8 : (pos26 (diff26 s)).p4 = s.p4 := move1 h54 a7
            have a9 : (pos26 (diff26 s)).p5 = s.p5 := move p4 a8
            have a10 : (pos26 (diff26 s)).h = s.h := move p5 a9
            have e : pos26 (diff26 s) = s := boxEq a0 a1 a4 a6 a7 a2 a3 a5 a8 a9 a10
            have q := frontOf (profile26 (diff26 s))
            rw [e] at q
            exact q
          · have a0 : (pos27 (diff27 s)).x1 = s.x1 := rfl
            have a1 : (pos27 (diff27 s)).x2 = s.x2 := move x1 a0
            have a2 : (pos27 (diff27 s)).p1 = s.p1 := move1 h21 a1
            have a3 : (pos27 (diff27 s)).p2 = s.p2 := move p1 a2
            have a4 : (pos27 (diff27 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
            have a5 : (pos27 (diff27 s)).p3 = s.p3 := move1 d3 a4
            have a6 : (pos27 (diff27 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
            have a7 : (pos27 (diff27 s)).p4 = s.p4 := move1 d4 a6
            have a8 : (pos27 (diff27 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
            have a9 : (pos27 (diff27 s)).p5 = s.p5 := move1 d5 a8
            have a10 : (pos27 (diff27 s)).h = s.h := move p5 a9
            have e : pos27 (diff27 s) = s := boxEq a0 a1 a4 a6 a8 a2 a3 a5 a7 a9 a10
            have q := frontOf (profile27 (diff27 s))
            rw [e] at q
            exact q
  · by_cases h32 : s.x3 < s.p2
    · by_cases h42 : s.x4 < s.p2
      · by_cases h52 : s.x5 < s.p2
        · have a0 : (pos28 (diff28 s)).x1 = s.x1 := rfl
          have a1 : (pos28 (diff28 s)).p1 = s.p1 := move1 d1 a0
          have a2 : (pos28 (diff28 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
          have a3 : (pos28 (diff28 s)).x3 = s.x3 := move x2 a2
          have a4 : (pos28 (diff28 s)).x4 = s.x4 := move x3 a3
          have a5 : (pos28 (diff28 s)).x5 = s.x5 := move x4 a4
          have a6 : (pos28 (diff28 s)).p2 = s.p2 := move1 h52 a5
          have a7 : (pos28 (diff28 s)).p3 = s.p3 := move p2 a6
          have a8 : (pos28 (diff28 s)).p4 = s.p4 := move p3 a7
          have a9 : (pos28 (diff28 s)).p5 = s.p5 := move p4 a8
          have a10 : (pos28 (diff28 s)).h = s.h := move p5 a9
          have e : pos28 (diff28 s) = s := boxEq a0 a2 a3 a4 a5 a1 a6 a7 a8 a9 a10
          have q := frontOf (profile28 (diff28 s))
          rw [e] at q
          exact q
        · by_cases h53 : s.x5 < s.p3
          · have a0 : (pos29 (diff29 s)).x1 = s.x1 := rfl
            have a1 : (pos29 (diff29 s)).p1 = s.p1 := move1 d1 a0
            have a2 : (pos29 (diff29 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
            have a3 : (pos29 (diff29 s)).x3 = s.x3 := move x2 a2
            have a4 : (pos29 (diff29 s)).x4 = s.x4 := move x3 a3
            have a5 : (pos29 (diff29 s)).p2 = s.p2 := move1 h42 a4
            have a6 : (pos29 (diff29 s)).x5 = s.x5 := move (Nat.le_of_not_lt h52) a5
            have a7 : (pos29 (diff29 s)).p3 = s.p3 := move1 h53 a6
            have a8 : (pos29 (diff29 s)).p4 = s.p4 := move p3 a7
            have a9 : (pos29 (diff29 s)).p5 = s.p5 := move p4 a8
            have a10 : (pos29 (diff29 s)).h = s.h := move p5 a9
            have e : pos29 (diff29 s) = s := boxEq a0 a2 a3 a4 a6 a1 a5 a7 a8 a9 a10
            have q := frontOf (profile29 (diff29 s))
            rw [e] at q
            exact q
          · by_cases h54 : s.x5 < s.p4
            · have a0 : (pos30 (diff30 s)).x1 = s.x1 := rfl
              have a1 : (pos30 (diff30 s)).p1 = s.p1 := move1 d1 a0
              have a2 : (pos30 (diff30 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
              have a3 : (pos30 (diff30 s)).x3 = s.x3 := move x2 a2
              have a4 : (pos30 (diff30 s)).x4 = s.x4 := move x3 a3
              have a5 : (pos30 (diff30 s)).p2 = s.p2 := move1 h42 a4
              have a6 : (pos30 (diff30 s)).p3 = s.p3 := move p2 a5
              have a7 : (pos30 (diff30 s)).x5 = s.x5 := move (Nat.le_of_not_lt h53) a6
              have a8 : (pos30 (diff30 s)).p4 = s.p4 := move1 h54 a7
              have a9 : (pos30 (diff30 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos30 (diff30 s)).h = s.h := move p5 a9
              have e : pos30 (diff30 s) = s := boxEq a0 a2 a3 a4 a7 a1 a5 a6 a8 a9 a10
              have q := frontOf (profile30 (diff30 s))
              rw [e] at q
              exact q
            · have a0 : (pos31 (diff31 s)).x1 = s.x1 := rfl
              have a1 : (pos31 (diff31 s)).p1 = s.p1 := move1 d1 a0
              have a2 : (pos31 (diff31 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
              have a3 : (pos31 (diff31 s)).x3 = s.x3 := move x2 a2
              have a4 : (pos31 (diff31 s)).x4 = s.x4 := move x3 a3
              have a5 : (pos31 (diff31 s)).p2 = s.p2 := move1 h42 a4
              have a6 : (pos31 (diff31 s)).p3 = s.p3 := move p2 a5
              have a7 : (pos31 (diff31 s)).p4 = s.p4 := move p3 a6
              have a8 : (pos31 (diff31 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
              have a9 : (pos31 (diff31 s)).p5 = s.p5 := move1 d5 a8
              have a10 : (pos31 (diff31 s)).h = s.h := move p5 a9
              have e : pos31 (diff31 s) = s := boxEq a0 a2 a3 a4 a8 a1 a5 a6 a7 a9 a10
              have q := frontOf (profile31 (diff31 s))
              rw [e] at q
              exact q
      · by_cases h43 : s.x4 < s.p3
        · by_cases h53 : s.x5 < s.p3
          · have a0 : (pos32 (diff32 s)).x1 = s.x1 := rfl
            have a1 : (pos32 (diff32 s)).p1 = s.p1 := move1 d1 a0
            have a2 : (pos32 (diff32 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
            have a3 : (pos32 (diff32 s)).x3 = s.x3 := move x2 a2
            have a4 : (pos32 (diff32 s)).p2 = s.p2 := move1 h32 a3
            have a5 : (pos32 (diff32 s)).x4 = s.x4 := move (Nat.le_of_not_lt h42) a4
            have a6 : (pos32 (diff32 s)).x5 = s.x5 := move x4 a5
            have a7 : (pos32 (diff32 s)).p3 = s.p3 := move1 h53 a6
            have a8 : (pos32 (diff32 s)).p4 = s.p4 := move p3 a7
            have a9 : (pos32 (diff32 s)).p5 = s.p5 := move p4 a8
            have a10 : (pos32 (diff32 s)).h = s.h := move p5 a9
            have e : pos32 (diff32 s) = s := boxEq a0 a2 a3 a5 a6 a1 a4 a7 a8 a9 a10
            have q := frontOf (profile32 (diff32 s))
            rw [e] at q
            exact q
          · by_cases h54 : s.x5 < s.p4
            · have a0 : (pos33 (diff33 s)).x1 = s.x1 := rfl
              have a1 : (pos33 (diff33 s)).p1 = s.p1 := move1 d1 a0
              have a2 : (pos33 (diff33 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
              have a3 : (pos33 (diff33 s)).x3 = s.x3 := move x2 a2
              have a4 : (pos33 (diff33 s)).p2 = s.p2 := move1 h32 a3
              have a5 : (pos33 (diff33 s)).x4 = s.x4 := move (Nat.le_of_not_lt h42) a4
              have a6 : (pos33 (diff33 s)).p3 = s.p3 := move1 h43 a5
              have a7 : (pos33 (diff33 s)).x5 = s.x5 := move (Nat.le_of_not_lt h53) a6
              have a8 : (pos33 (diff33 s)).p4 = s.p4 := move1 h54 a7
              have a9 : (pos33 (diff33 s)).p5 = s.p5 := move p4 a8
              have a10 : (pos33 (diff33 s)).h = s.h := move p5 a9
              have e : pos33 (diff33 s) = s := boxEq a0 a2 a3 a5 a7 a1 a4 a6 a8 a9 a10
              have q := frontOf (profile33 (diff33 s))
              rw [e] at q
              exact q
            · have a0 : (pos34 (diff34 s)).x1 = s.x1 := rfl
              have a1 : (pos34 (diff34 s)).p1 = s.p1 := move1 d1 a0
              have a2 : (pos34 (diff34 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
              have a3 : (pos34 (diff34 s)).x3 = s.x3 := move x2 a2
              have a4 : (pos34 (diff34 s)).p2 = s.p2 := move1 h32 a3
              have a5 : (pos34 (diff34 s)).x4 = s.x4 := move (Nat.le_of_not_lt h42) a4
              have a6 : (pos34 (diff34 s)).p3 = s.p3 := move1 h43 a5
              have a7 : (pos34 (diff34 s)).p4 = s.p4 := move p3 a6
              have a8 : (pos34 (diff34 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
              have a9 : (pos34 (diff34 s)).p5 = s.p5 := move1 d5 a8
              have a10 : (pos34 (diff34 s)).h = s.h := move p5 a9
              have e : pos34 (diff34 s) = s := boxEq a0 a2 a3 a5 a8 a1 a4 a6 a7 a9 a10
              have q := frontOf (profile34 (diff34 s))
              rw [e] at q
              exact q
        · by_cases h54 : s.x5 < s.p4
          · have a0 : (pos35 (diff35 s)).x1 = s.x1 := rfl
            have a1 : (pos35 (diff35 s)).p1 = s.p1 := move1 d1 a0
            have a2 : (pos35 (diff35 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
            have a3 : (pos35 (diff35 s)).x3 = s.x3 := move x2 a2
            have a4 : (pos35 (diff35 s)).p2 = s.p2 := move1 h32 a3
            have a5 : (pos35 (diff35 s)).p3 = s.p3 := move p2 a4
            have a6 : (pos35 (diff35 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
            have a7 : (pos35 (diff35 s)).x5 = s.x5 := move x4 a6
            have a8 : (pos35 (diff35 s)).p4 = s.p4 := move1 h54 a7
            have a9 : (pos35 (diff35 s)).p5 = s.p5 := move p4 a8
            have a10 : (pos35 (diff35 s)).h = s.h := move p5 a9
            have e : pos35 (diff35 s) = s := boxEq a0 a2 a3 a6 a7 a1 a4 a5 a8 a9 a10
            have q := frontOf (profile35 (diff35 s))
            rw [e] at q
            exact q
          · have a0 : (pos36 (diff36 s)).x1 = s.x1 := rfl
            have a1 : (pos36 (diff36 s)).p1 = s.p1 := move1 d1 a0
            have a2 : (pos36 (diff36 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
            have a3 : (pos36 (diff36 s)).x3 = s.x3 := move x2 a2
            have a4 : (pos36 (diff36 s)).p2 = s.p2 := move1 h32 a3
            have a5 : (pos36 (diff36 s)).p3 = s.p3 := move p2 a4
            have a6 : (pos36 (diff36 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
            have a7 : (pos36 (diff36 s)).p4 = s.p4 := move1 d4 a6
            have a8 : (pos36 (diff36 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
            have a9 : (pos36 (diff36 s)).p5 = s.p5 := move1 d5 a8
            have a10 : (pos36 (diff36 s)).h = s.h := move p5 a9
            have e : pos36 (diff36 s) = s := boxEq a0 a2 a3 a6 a8 a1 a4 a5 a7 a9 a10
            have q := frontOf (profile36 (diff36 s))
            rw [e] at q
            exact q
    · by_cases h43 : s.x4 < s.p3
      · by_cases h53 : s.x5 < s.p3
        · have a0 : (pos37 (diff37 s)).x1 = s.x1 := rfl
          have a1 : (pos37 (diff37 s)).p1 = s.p1 := move1 d1 a0
          have a2 : (pos37 (diff37 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
          have a3 : (pos37 (diff37 s)).p2 = s.p2 := move1 stepTwo a2
          have a4 : (pos37 (diff37 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
          have a5 : (pos37 (diff37 s)).x4 = s.x4 := move x3 a4
          have a6 : (pos37 (diff37 s)).x5 = s.x5 := move x4 a5
          have a7 : (pos37 (diff37 s)).p3 = s.p3 := move1 h53 a6
          have a8 : (pos37 (diff37 s)).p4 = s.p4 := move p3 a7
          have a9 : (pos37 (diff37 s)).p5 = s.p5 := move p4 a8
          have a10 : (pos37 (diff37 s)).h = s.h := move p5 a9
          have e : pos37 (diff37 s) = s := boxEq a0 a2 a4 a5 a6 a1 a3 a7 a8 a9 a10
          have q := frontOf (profile37 (diff37 s))
          rw [e] at q
          exact q
        · by_cases h54 : s.x5 < s.p4
          · have a0 : (pos38 (diff38 s)).x1 = s.x1 := rfl
            have a1 : (pos38 (diff38 s)).p1 = s.p1 := move1 d1 a0
            have a2 : (pos38 (diff38 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
            have a3 : (pos38 (diff38 s)).p2 = s.p2 := move1 stepTwo a2
            have a4 : (pos38 (diff38 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
            have a5 : (pos38 (diff38 s)).x4 = s.x4 := move x3 a4
            have a6 : (pos38 (diff38 s)).p3 = s.p3 := move1 h43 a5
            have a7 : (pos38 (diff38 s)).x5 = s.x5 := move (Nat.le_of_not_lt h53) a6
            have a8 : (pos38 (diff38 s)).p4 = s.p4 := move1 h54 a7
            have a9 : (pos38 (diff38 s)).p5 = s.p5 := move p4 a8
            have a10 : (pos38 (diff38 s)).h = s.h := move p5 a9
            have e : pos38 (diff38 s) = s := boxEq a0 a2 a4 a5 a7 a1 a3 a6 a8 a9 a10
            have q := frontOf (profile38 (diff38 s))
            rw [e] at q
            exact q
          · have a0 : (pos39 (diff39 s)).x1 = s.x1 := rfl
            have a1 : (pos39 (diff39 s)).p1 = s.p1 := move1 d1 a0
            have a2 : (pos39 (diff39 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
            have a3 : (pos39 (diff39 s)).p2 = s.p2 := move1 stepTwo a2
            have a4 : (pos39 (diff39 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
            have a5 : (pos39 (diff39 s)).x4 = s.x4 := move x3 a4
            have a6 : (pos39 (diff39 s)).p3 = s.p3 := move1 h43 a5
            have a7 : (pos39 (diff39 s)).p4 = s.p4 := move p3 a6
            have a8 : (pos39 (diff39 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
            have a9 : (pos39 (diff39 s)).p5 = s.p5 := move1 d5 a8
            have a10 : (pos39 (diff39 s)).h = s.h := move p5 a9
            have e : pos39 (diff39 s) = s := boxEq a0 a2 a4 a5 a8 a1 a3 a6 a7 a9 a10
            have q := frontOf (profile39 (diff39 s))
            rw [e] at q
            exact q
      · by_cases h54 : s.x5 < s.p4
        · have a0 : (pos40 (diff40 s)).x1 = s.x1 := rfl
          have a1 : (pos40 (diff40 s)).p1 = s.p1 := move1 d1 a0
          have a2 : (pos40 (diff40 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
          have a3 : (pos40 (diff40 s)).p2 = s.p2 := move1 stepTwo a2
          have a4 : (pos40 (diff40 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
          have a5 : (pos40 (diff40 s)).p3 = s.p3 := move1 d3 a4
          have a6 : (pos40 (diff40 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
          have a7 : (pos40 (diff40 s)).x5 = s.x5 := move x4 a6
          have a8 : (pos40 (diff40 s)).p4 = s.p4 := move1 h54 a7
          have a9 : (pos40 (diff40 s)).p5 = s.p5 := move p4 a8
          have a10 : (pos40 (diff40 s)).h = s.h := move p5 a9
          have e : pos40 (diff40 s) = s := boxEq a0 a2 a4 a6 a7 a1 a3 a5 a8 a9 a10
          have q := frontOf (profile40 (diff40 s))
          rw [e] at q
          exact q
        · have a0 : (pos41 (diff41 s)).x1 = s.x1 := rfl
          have a1 : (pos41 (diff41 s)).p1 = s.p1 := move1 d1 a0
          have a2 : (pos41 (diff41 s)).x2 = s.x2 := move (Nat.le_of_not_lt h21) a1
          have a3 : (pos41 (diff41 s)).p2 = s.p2 := move1 stepTwo a2
          have a4 : (pos41 (diff41 s)).x3 = s.x3 := move (Nat.le_of_not_lt h32) a3
          have a5 : (pos41 (diff41 s)).p3 = s.p3 := move1 d3 a4
          have a6 : (pos41 (diff41 s)).x4 = s.x4 := move (Nat.le_of_not_lt h43) a5
          have a7 : (pos41 (diff41 s)).p4 = s.p4 := move1 d4 a6
          have a8 : (pos41 (diff41 s)).x5 = s.x5 := move (Nat.le_of_not_lt h54) a7
          have a9 : (pos41 (diff41 s)).p5 = s.p5 := move1 d5 a8
          have a10 : (pos41 (diff41 s)).h = s.h := move p5 a9
          have e : pos41 (diff41 s) = s := boxEq a0 a2 a4 a6 a8 a1 a3 a5 a7 a9 a10
          have q := frontOf (profile41 (diff41 s))
          rw [e] at q
          exact q

#print axioms everyBack
#print axioms everyFront

end WidthSix
