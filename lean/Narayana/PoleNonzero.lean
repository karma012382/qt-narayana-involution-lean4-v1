import Narayana.Symmetry
import NaturalArithmetic

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def rise (M : Nat) : Nat → Nat :=
  Nat.rec (fun a => Nat.rec 1 (fun _ _ => 0) a)
    (fun _ f a => Nat.rec 1 (fun a r => f (a+1) + r) a) M

theorem choose0 (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
theorem rise0 (n : Nat) : rise n 0 = 1 := by cases n <;> rfl
theorem choosePos (n k : Nat) (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.zero_lt_succ _
    | succ k => exact (Nat.not_succ_le_zero _ h).elim
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_lt_succ _
    | succ k => exact Nat.lt_of_lt_of_le (ih k (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

theorem factPos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

theorem riseFact (L a : Nat) : rise (L+1) a * fact a * fact L = fact (L+a) := by
  induction L generalizing a with
  | zero =>
    have one : ∀ a, rise 1 a = 1 := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih => change 0 + rise 1 a = 1; rw [ih]
    rw [one,Nat.one_mul,Nat.zero_add]; exact Nat.mul_one _
  | succ L ih =>
    induction a with
    | zero => rw [rise0,Nat.one_mul]; exact Nat.one_mul _
    | succ a ia =>
      have p := ih (a+1)
      change (rise (L+1) (a+1) + rise (L+1+1) a) * ((a+1) * fact a) * ((L+1) * fact L) = _
      rw [show L+1+(a+1) = (L+(a+1))+1 from by nring [L,a]]
      change _ = (L+(a+1)+1) * fact (L+(a+1))
      change rise (L+1) (a+1) * ((a+1) * fact a) * fact L = _ at p
      change rise (L+1+1) a * fact a * ((L+1) * fact L) = _ at ia
      rw [show L+1+a = L+(a+1) from by nring [L,a]] at ia
      generalize fact (L+(a+1)) = X at p ia
      rw [show (L+(a+1)+1) * X = (L+1) * X + (a+1) * X from by nring [L,a,X]]
      rw [show (L+1)*X = (L+1) * (rise (L+1) (a+1) * ((a+1) * fact a) * fact L) from by rw [p]]
      rw [show (a+1)*X = (a+1) * (rise (L+1+1) a * fact a * ((L+1) * fact L)) from by rw [ia]]
      generalize rise (L+1) (a+1) = u
      generalize rise (L+1+1) a = v
      generalize fact a = f
      generalize fact L = g
      nring [L,a,u,v,f,g]

def multi : Nat → List Nat → Nat
  | _, [] => 1
  | M, a::ds => rise M a * multi (M+a) ds
def sumL (ds : List Nat) : Nat := ds.foldr (· + ·) 0
def factL (ds : List Nat) : Nat := ds.foldr (fun a b => fact a * b) 1

theorem multiFact (L : Nat) (ds : List Nat) :
    multi (L+1) ds * (fact L * factL ds) = fact (L + sumL ds) := by
  induction ds generalizing L with
  | nil => change 1 * (fact L * 1) = fact L; rw [Nat.one_mul,Nat.mul_one]
  | cons a ds ih =>
    have p := ih (L+a)
    have q := riseFact L a
    change rise (L+1) a * multi (L+1+a) ds * (fact L * (fact a * factL ds)) = fact (L+(a+sumL ds))
    rw [← Nat.add_assoc,← p,← q,show L+1+a = L+a+1 from by nring [L,a]]
    generalize multi (L+a+1) ds = x
    generalize rise (L+1) a = y
    generalize fact L = z
    generalize fact a = u
    generalize factL ds = v
    nring [x,y,z,u,v]

def down (b : Nat) (ds : List Nat) : List Nat := match b, ds with
  | _, [] => []
  | 0, a::ds => (a-1)::ds
  | b+1, a::ds => a::down b ds
def up (b : Nat) (ds : List Nat) : List Nat := match b, ds with
  | _, [] => []
  | 0, a::ds => (a+1)::ds
  | b+1, a::ds => a::up b ds

theorem pascal (M : Nat) (ds : List Nat) :
    multi (M+1) ds = multi M ds +
      total (seq ds.length) (fun b => if 0 < readV ds b then multi (M+1) (down b ds) else 0) := by
  induction ds generalizing M with
  | nil => rfl
  | cons a ds ih =>
    have t : total (seq (a::ds).length)
        (fun b => if 0 < readV (a::ds) b then multi (M+1) (down b (a::ds)) else 0) =
        (if 0 < a then multi (M+1) ((a-1)::ds) else 0) +
        rise (M+1) a * total (seq ds.length)
          (fun b => if 0 < readV ds b then multi (M+a+1) (down b ds) else 0) := by
      change total (0::(seq ds.length).map Nat.succ) _ = _
      rw [tot,totMap,← totScale]
      refine pairCongr rfl ?_
      apply totEq
      intro b _
      change (if 0 < readV ds b then rise (M+1) a * multi (M+1+a) (down b ds) else 0) = _
      rw [show M+1+a = M+a+1 from by nring [M,a]]
      by_cases h : 0 < readV ds b
      · rw [ite_eq_left h,ite_eq_left h]
      · rw [ite_eq_right h,ite_eq_right h,Nat.mul_zero]
    rw [t]
    have p := ih (M+a)
    change rise (M+1) a * multi (M+1+a) ds = rise M a * multi (M+a) ds + _
    rw [show M+1+a = M+a+1 from by nring [M,a]]
    generalize total (seq ds.length)
      (fun b => if 0 < readV ds b then multi (M+a+1) (down b ds) else 0) = S at p
    cases a with
    | zero =>
      rw [ite_eq_right (Nat.lt_irrefl 0),rise0,rise0,Nat.one_mul,Nat.one_mul,Nat.one_mul,Nat.zero_add]
      exact p
    | succ a =>
      rw [ite_eq_left (Nat.zero_lt_succ a)]
      change (rise M (a+1) + rise (M+1) a) * multi (M+(a+1)+1) ds = rise M (a+1) * multi (M+(a+1)) ds +
        (rise (M+1) a * multi (M+1+a) ds + (rise M (a+1) + rise (M+1) a) * S)
      rw [show M+1+a = M+(a+1) from by nring [M,a],p]
      generalize multi (M+(a+1)) ds = x
      generalize rise M (a+1) = y
      generalize rise (M+1) a = z
      nring [x,y,z,S]

def oddN (n : Nat) : Bool := Nat.rec false (fun _ b => !b) n
def wsum (c : Nat) : List Nat → Nat
  | [] => 0
  | a::ds => c*a + wsum (c+1) ds
def parts (j s : Nat) : List (List Nat) := sift (fun ds => decide (wsum 1 ds = s)) (vectors j s)

theorem wsumLe (ds : List Nat) (c : Nat) (b : Nat) (h : b < ds.length) :
    readV ds b ≤ wsum (c+1) ds := by
  induction ds generalizing c b with
  | nil => exact (Nat.not_succ_le_zero _ h).elim
  | cons a ds ih =>
    cases b with
    | zero =>
      change a ≤ (c+1)*a + _
      exact Nat.le_trans (Nat.le_mul_of_pos_left a (Nat.zero_lt_succ c)) (Nat.le_add_right _ _)
    | succ b => exact Nat.le_trans (ih (c+1) b (Nat.le_of_succ_le_succ h)) (Nat.le_add_left _ _)

theorem partsMem {j s : Nat} {ds : List Nat} : ds ∈ parts j s ↔ ds.length = j ∧ wsum 1 ds = s := by
  constructor
  · intro h
    have a := siftMem.mp h
    exact ⟨(vecFull a.1).1,of_decide_eq_true a.2⟩
  · rintro ⟨l,w⟩
    refine siftMem.mpr ⟨?_,decide_eq_true w⟩
    rw [← l]
    exact vectorsIn (fun b hb => Nat.le_trans (wsumLe ds 0 b hb) (Nat.le_of_eq w))
theorem partsUnique (j s : Nat) : Unique (parts j s) := siftUnique _ (vectorsUnique _ _)

theorem predSucc {a : Nat} (h : 0 < a) : a-1+1 = a := by
  cases a with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | succ a => rfl

theorem downFacts (ds : List Nat) (b c : Nat) (l : b < ds.length) (h : 0 < readV ds b) :
    (down b ds).length = ds.length ∧ wsum c (down b ds) + (c+b) = wsum c ds ∧
    sumL (down b ds) + 1 = sumL ds ∧ up b (down b ds) = ds := by
  induction ds generalizing b c with
  | nil => exact (Nat.not_succ_le_zero _ l).elim
  | cons a ds ih =>
    cases b with
    | zero =>
      have e : a-1+1 = a := predSucc h
      refine ⟨rfl,?_,?_,congrArg (· :: ds) e⟩
      · change c*(a-1) + wsum (c+1) ds + c = c*a + wsum (c+1) ds
        rw [show c*a = c*(a-1+1) from by rw [e]]
        generalize wsum (c+1) ds = w
        generalize a-1 = t
        nring [c,t,w]
      · change (a-1) + sumL ds + 1 = a + sumL ds
        rw [Nat.add_right_comm,e]
    | succ b =>
      obtain ⟨p,q,r,t⟩ := ih b (c+1) (Nat.le_of_succ_le_succ l) h
      refine ⟨congrArg Nat.succ p,?_,?_,congrArg (List.cons a) t⟩
      · change c*a + wsum (c+1) (down b ds) + (c+(b+1)) = c*a + wsum (c+1) ds
        rw [← q]
        generalize wsum (c+1) (down b ds) = w
        nring [c,a,w,b]
      · change a + sumL (down b ds) + 1 = a + sumL ds
        rw [← r,Nat.add_assoc]

theorem upFacts (ds : List Nat) (b c : Nat) (l : b < ds.length) :
    (up b ds).length = ds.length ∧ wsum c (up b ds) = wsum c ds + (c+b) ∧
    sumL (up b ds) = sumL ds + 1 ∧ down b (up b ds) = ds ∧ 0 < readV (up b ds) b := by
  induction ds generalizing b c with
  | nil => exact (Nat.not_succ_le_zero _ l).elim
  | cons a ds ih =>
    cases b with
    | zero =>
      refine ⟨rfl,?_,?_,rfl,Nat.zero_lt_succ _⟩
      · change c*(a+1) + wsum (c+1) ds = c*a + wsum (c+1) ds + c
        generalize wsum (c+1) ds = w
        nring [c,a,w]
      · change a+1 + sumL ds = a + sumL ds + 1
        exact Nat.add_right_comm _ _ _
    | succ b =>
      obtain ⟨p,q,r,t,u⟩ := ih b (c+1) (Nat.le_of_succ_le_succ l)
      refine ⟨congrArg Nat.succ p,?_,?_,congrArg (List.cons a) t,u⟩
      · change c*a + wsum (c+1) (up b ds) = c*a + wsum (c+1) ds + (c+(b+1))
        rw [q]
        generalize wsum (c+1) ds = w
        nring [c,a,w,b]
      · change a + sumL (up b ds) = a + sumL ds + 1
        rw [r,Nat.add_assoc]

def part (j M s : Nat) (p : Bool) : Nat :=
  total (parts j s) (fun ds => if decide (oddN (sumL ds) = p) then multi M ds else 0)

theorem notEq {a p : Bool} : (!a) = p ↔ a = !p := by cases a <;> cases p <;> decide

theorem partShift (j M s : Nat) (p : Bool) {b : Nat} (hb : b < j) :
    total (parts j s) (fun ds =>
      if decide (oddN (sumL ds) = p) && decide (0 < readV ds b) then multi M (down b ds) else 0) =
    (if b+1 ≤ s then part j M (s-(b+1)) (!p) else 0) := by
  by_cases h : b+1 ≤ s
  · rw [ite_eq_left h]
    refine transferW (partsUnique _ _) (partsUnique _ _) _ _ (down b) (up b) _ _ ?_ ?_ (fun _ _ _ => rfl)
    · intro ds m q
      obtain ⟨l,w⟩ := partsMem.mp m
      have qq := both q
      have d := downFacts ds b 1 (by rw [l]; exact hb) (of_decide_eq_true qq.2)
      refine ⟨partsMem.mpr ⟨d.1.trans l,?_⟩,?_,d.2.2.2⟩
      · rw [← w,← d.2.1,Nat.add_comm 1 b,dropR]
      · apply decide_eq_true
        have o : oddN (sumL ds) = p := of_decide_eq_true qq.1
        rw [← d.2.2.1] at o
        exact notEq.mp o
    · intro ds m q
      obtain ⟨l,w⟩ := partsMem.mp m
      have d := upFacts ds b 1 (by rw [l]; exact hb)
      refine ⟨partsMem.mpr ⟨d.1.trans l,?_⟩,?_,d.2.2.2.1⟩
      · rw [d.2.1,w,Nat.add_comm 1 b,rejoinR h]
      · have o : oddN (sumL (up b ds)) = p := by
          rw [d.2.2.1]; exact notEq.mpr (of_decide_eq_true q)
        rw [o,decide_eq_true rfl,decide_eq_true d.2.2.2.2]; rfl
  · rw [ite_eq_right h]
    apply totOff
    intro ds m
    obtain ⟨l,w⟩ := partsMem.mp m
    apply ite_eq_right
    intro q
    have d := downFacts ds b 1 (by rw [l]; exact hb) (of_decide_eq_true (both q).2)
    apply h
    rw [← w,← d.2.1,Nat.add_comm b 1]
    exact Nat.le_add_left _ _

theorem partStep (j M s : Nat) (p : Bool) :
    part j (M+1) s p = part j M s p +
      total (seq j) (fun b => if b+1 ≤ s then part j (M+1) (s-(b+1)) (!p) else 0) := by
  have e : total (seq j) (fun b => if b+1 ≤ s then part j (M+1) (s-(b+1)) (!p) else 0) =
      total (parts j s) (fun ds => total (seq j) (fun b =>
        if decide (oddN (sumL ds) = p) && decide (0 < readV ds b) then multi (M+1) (down b ds) else 0)) := by
    rw [(totalBuilt (parts j s)).commute (totalBuilt (seq j)) (fun ds b =>
        if decide (oddN (sumL ds) = p) && decide (0 < readV ds b) then multi (M+1) (down b ds) else 0)]
    exact totEq _ (fun b hb => (partShift j (M+1) s p (inSeq.mp hb)).symm)
  rw [e,part,part,← totPlus]
  apply totEq
  intro ds m
  have l := (partsMem.mp m).1
  by_cases o : oddN (sumL ds) = p
  · rw [ite_eq_left (decide_eq_true o),ite_eq_left (decide_eq_true o),pascal,l]
    refine pairCongr rfl (totEq _ ?_)
    intro b _
    rw [decide_eq_true o]
    by_cases h : 0 < readV ds b
    · rw [ite_eq_left h,decide_eq_true h]; rfl
    · rw [ite_eq_right h,decide_eq_false h]; rfl
  · rw [ite_eq_right (fun t => o (of_decide_eq_true t)),ite_eq_right (fun t => o (of_decide_eq_true t))]
    refine ((Nat.zero_add _).trans (totOff ?_)).symm
    intro b _
    rw [decide_eq_false o]; rfl

theorem fullTail {j s : Nat} (h : s ≤ j) (f : Nat → Nat) :
    total (seq j) (fun b => if b+1 ≤ s then f (s-(b+1)) else 0) = total (seq s) f := by
  have key : ∀ a, a < s → s-(a+1) < s ∧ s-(s-(a+1)+1) = a := by
    intro a ha
    have e : s-(a+1)+(a+1) = s := rejoinR ha
    generalize s-(a+1) = t at e
    subst e
    refine ⟨?_,?_⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le a)) t)
    · rw [show t+(a+1) = a+(t+1) from by nring [t,a],dropR]
  have a := transferW (seqUnique j) (seqUnique s) (fun b => decide (b+1 ≤ s)) (fun _ => true)
    (fun b => s-(b+1)) (fun a => s-(a+1)) (fun b => f (s-(b+1))) f
    (fun b _ q => ⟨inSeq.mpr (key b (of_decide_eq_true q)).1,rfl,(key b (of_decide_eq_true q)).2⟩)
    (fun a m _ => ⟨inSeq.mpr (Nat.lt_of_lt_of_le (key a (inSeq.mp m)).1 h),
      decide_eq_true (key a (inSeq.mp m)).1,(key a (inSeq.mp m)).2⟩)
    (fun _ _ _ => rfl)
  refine Eq.trans (totEq _ ?_) a
  intro b _
  by_cases t : b+1 ≤ s
  · rw [ite_eq_left t,ite_eq_left (decide_eq_true t)]
  · rw [ite_eq_right t,ite_eq_right (fun q => t (of_decide_eq_true q))]

def side (M s : Nat) (p : Bool) : Nat := if oddN s = p then choose M s else 0

theorem sidePascal (M s : Nat) (p : Bool) : side (M+1) (s+1) p = side M s (!p) + side M (s+1) p := by
  have q : oddN (s+1) = !oddN s := rfl
  unfold side
  rw [q]
  change (if (!oddN s) = p then choose M s + choose M (s+1) else 0) = _
  cases oddN s <;> cases p
  · exact (Nat.zero_add _).symm
  · rfl
  · rfl
  · exact (Nat.zero_add _).symm

theorem altBinomial (M s : Nat) :
    side (M+1) s true + total (seq s) (fun a => side (M+1) a true) + side M s false =
    side (M+1) s false + total (seq s) (fun a => side (M+1) a false) + side M s true := by
  induction s with
  | zero =>
    change 0 + 0 + choose M 0 = choose (M+1) 0 + 0 + 0
    rw [choose0,choose0]
  | succ s ih =>
    rw [lastTerm,lastTerm,sidePascal,sidePascal]
    change side M s false + side M (s+1) true + _ + _ = side M s true + side M (s+1) false + _ + _
    generalize side (M+1) s true = a at ih
    generalize side (M+1) s false = b at ih
    generalize total (seq s) (fun a => side (M+1) a true) = c at ih
    generalize total (seq s) (fun a => side (M+1) a false) = d at ih
    generalize side M s false = e at ih
    generalize side M s true = f at ih
    generalize side M (s+1) true = g
    generalize side M (s+1) false = h
    exact Nat.le_antisymm (by lin [a,b,c,d,e,f,g,h] using ih) (by lin [a,b,c,d,e,f,g,h] using ih.symm)

theorem wsumZero {ds : List Nat} {c : Nat} (h : wsum (c+1) ds = 0) :
    sumL ds = 0 ∧ ds = tab ds.length (fun _ => 0) := by
  have z : ∀ b, b < ds.length → readV ds b = 0 := fun b l =>
    Nat.eq_zero_of_le_zero (Nat.le_trans (wsumLe ds c b l) (Nat.le_of_eq h))
  have e : ds = tab ds.length (fun _ => 0) := (readTab ds.length ds rfl).symm.trans (tabEq z)
  refine ⟨?_,e⟩
  have s : ∀ js : List Nat, sumL (js.map (fun _ => 0)) = 0 := by
    intro js
    induction js with
    | nil => rfl
    | cons _ _ ih => exact (Nat.zero_add _).trans ih
  rw [e]; exact s _

theorem multiZeros (M : Nat) (js : List Nat) : multi M (js.map (fun _ => 0)) = 1 := by
  induction js with
  | nil => rfl
  | cons _ js ih =>
    change rise M 0 * multi (M+0) (js.map (fun _ => 0)) = 1
    rw [rise0,Nat.one_mul]; exact ih

theorem partAtZero (j M : Nat) : part j M 0 false = 1 ∧ part j M 0 true = 0 := by
  have s : sumL (tab j (fun _ => 0)) = 0 := by
    have k : ∀ js : List Nat, sumL (js.map (fun _ => 0)) = 0 := by
      intro js
      induction js with
      | nil => rfl
      | cons _ _ ih => exact (Nat.zero_add _).trans ih
    exact k _
  have w : ∀ (js : List Nat) c, wsum c (js.map (fun _ => 0)) = 0 := by
    intro js
    induction js with
    | nil => intro _; rfl
    | cons _ js ih =>
      intro c
      change c*0 + wsum (c+1) _ = 0
      rw [ih]; rfl
  constructor
  · have m : tab j (fun _ => 0) ∈ parts j 0 := partsMem.mpr ⟨tabFull _ _,w _ _⟩
    refine (focus (partsUnique j 0) m _ ?_).trans ?_
    · intro ds md n
      obtain ⟨l,q⟩ := partsMem.mp md
      have e := (wsumZero q).2
      rw [l] at e
      exact (n e).elim
    · rw [ite_eq_left (decide_eq_true (by rw [s]; rfl))]
      exact multiZeros _ _
  · apply totOff
    intro ds md
    apply ite_eq_right
    intro q
    have o := of_decide_eq_true q
    rw [(wsumZero (partsMem.mp md).2).1] at o
    cases o

theorem multiNone (ds : List Nat) (h : sumL ds = 0 → False) : multi 0 ds = 0 := by
  induction ds with
  | nil => exact (h rfl).elim
  | cons a ds ih =>
    change rise 0 a * multi (0+a) ds = 0
    cases a with
    | zero =>
      rw [rise0,Nat.one_mul]
      exact ih (fun e => h ((Nat.zero_add _).trans e))
    | succ a => exact Nat.zero_mul _

theorem closedForm (j : Nat) : ∀ s, s ≤ j → ∀ M,
    part j M s false + side M s true = part j M s true + side M s false := by
  have go : ∀ n s, s < n → s ≤ j → ∀ M,
      part j M s false + side M s true = part j M s true + side M s false := by
    intro n
    induction n with
    | zero => intro s l; exact (Nat.not_succ_le_zero _ l).elim
    | succ n ih =>
      intro s l hj M
      cases s with
      | zero =>
        rw [(partAtZero j M).1,(partAtZero j M).2]
        change 1 + 0 = 0 + choose M 0
        rw [choose0]
      | succ s =>
        induction M with
        | zero =>
          have z : ∀ p, part j 0 (s+1) p = 0 := by
            intro p
            apply totOff
            intro ds m
            have t : multi 0 ds = 0 := by
              apply multiNone
              intro e
              have w := (partsMem.mp m).2
              have a : ∀ (ds : List Nat) c, sumL ds = 0 → wsum c ds = 0 := by
                intro ds
                induction ds with
                | nil => intro _ _; rfl
                | cons a ds ih =>
                  intro c h
                  change a + sumL ds = 0 at h
                  have b : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))
                  rw [b,Nat.zero_add] at h
                  change c*a + wsum (c+1) ds = 0
                  rw [b,ih _ h]; rfl
              rw [a ds 1 e] at w
              cases w
            rw [t]; split <;> rfl
          rw [z,z]
          have c : ∀ p, side 0 (s+1) p = 0 := by
            intro p; unfold side; split <;> rfl
          rw [c,c]
        | succ M im =>
          have a := partStep j M (s+1) false
          have b := partStep j M (s+1) true
          rw [fullTail hj (fun x => part j (M+1) x (!false))] at a
          rw [fullTail hj (fun x => part j (M+1) x (!true))] at b
          have c : total (seq (s+1)) (fun x => part j (M+1) x false) +
              total (seq (s+1)) (fun x => side (M+1) x true) =
              total (seq (s+1)) (fun x => part j (M+1) x true) +
              total (seq (s+1)) (fun x => side (M+1) x false) := by
            rw [← totPlus,← totPlus]
            apply totEq
            intro x hx
            have k := inSeq.mp hx
            exact ih x (Nat.lt_of_lt_of_le k (Nat.le_of_lt_succ l)) (Nat.le_trans (Nat.le_of_lt k) hj) _
          have d := altBinomial M (s+1)
          rw [a,b]
          change part j M (s+1) false + total (seq (s+1)) (fun x => part j (M+1) x true) + _ =
            part j M (s+1) true + total (seq (s+1)) (fun x => part j (M+1) x false) + _
          generalize total (seq (s+1)) (fun x => part j (M+1) x false) = x1 at c
          generalize total (seq (s+1)) (fun x => part j (M+1) x true) = x2 at c
          generalize total (seq (s+1)) (fun x => side (M+1) x true) = x3 at c d
          generalize total (seq (s+1)) (fun x => side (M+1) x false) = x4 at c d
          generalize part j M (s+1) false = x5 at im
          generalize part j M (s+1) true = x6 at im
          generalize side M (s+1) true = x7 at im d
          generalize side M (s+1) false = x8 at im d
          generalize side (M+1) (s+1) true = x9 at d
          generalize side (M+1) (s+1) false = x10 at d
          exact Nat.le_antisymm
            (by lin [x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] using im, c.symm, d)
            (by lin [x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] using im.symm, c, d.symm)
  exact fun s h => go (s+1) s (Nat.lt_succ_self _) h

theorem divide (j k : Nat) : ∃ L s, k = (j+1)*L+s ∧ s ≤ j := by
  induction k with
  | zero => exact ⟨0,0,rfl,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨L,s,e,h⟩ := ih
    by_cases q : s = j
    · refine ⟨L+1,0,?_,Nat.zero_le _⟩
      rw [e,q]; nring [j,L]
    · exact ⟨L,s+1,congrArg Nat.succ e,Nat.lt_of_le_of_ne h q⟩

theorem pole_value {k i j : Nat} (hk : (i+1)*(j+1) ≤ k) (h : j ≤ i) :
    ∃ L s, k = (j+1)*L+s ∧ s ≤ j ∧ i < L ∧
      part j (L+1) s false + side (L+1) s true = part j (L+1) s true + side (L+1) s false ∧
      0 < choose (L+1) s := by
  obtain ⟨L,s,e,hs⟩ := divide j k
  have hi : i < L := by
    apply Nat.lt_of_not_le
    intro t
    apply Nat.lt_irrefl k
    have a : (j+1)*L ≤ (j+1)*i := Nat.mul_le_mul_left _ t
    have b : k ≤ (j+1)*i+j := by rw [e]; exact Nat.add_le_add a hs
    have c : (j+1)*i+j < (i+1)*(j+1) := by
      rw [show (i+1)*(j+1) = (j+1)*i+j+1 from by nring [i,j]]
      exact Nat.lt_succ_self _
    exact Nat.lt_of_le_of_lt b (Nat.lt_of_lt_of_le c hk)
  exact ⟨L,s,e,hs,hi,closedForm j s hs (L+1),choosePos _ _
    (Nat.le_trans hs (Nat.le_trans h (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_succ _))))⟩

theorem pole_nonzero {k i j : Nat} (hk : (i+1)*(j+1) ≤ k) (h : j ≤ i) :
    ∃ L s, k = (j+1)*L+s ∧ s ≤ j ∧ i < L ∧ part j (L+1) s false ≠ part j (L+1) s true := by
  obtain ⟨L,s,e,hs,hi,v,p⟩ := pole_value hk h
  refine ⟨L,s,e,hs,hi,fun q => ?_⟩
  rw [q] at v
  have w : side (L+1) s true = side (L+1) s false :=
    cancel ((Nat.add_comm _ _).trans (v.trans (Nat.add_comm _ _)))
  unfold side at w
  cases o : oddN s with
  | false => rw [o] at w; exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le p (Nat.le_of_eq w.symm))
  | true => rw [o] at w; exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le p (Nat.le_of_eq w))

theorem riseChoose (L a : Nat) : rise (L+1) a = choose (L+a) a := by
  have big : ∀ n t, choose n (n+t+1) = 0 := by
    intro n
    induction n with
    | zero => intro t; rfl
    | succ n ih =>
      intro t
      rw [show n+1+t+1 = n+t+1+1 from by nring [n,t]]
      change choose n (n+t+1) + choose n (n+(t+1)+1) = 0
      rw [ih,ih]
  induction L generalizing a with
  | zero =>
    induction a with
    | zero => rfl
    | succ a ih =>
      change 0 + rise 1 a = choose (0+a) a + choose (0+a) (a+1)
      rw [ih,Nat.zero_add,Nat.zero_add,show choose a (a+1) = 0 from big a 0,Nat.add_zero]
  | succ L ih =>
    induction a with
    | zero => rw [rise0,choose0]
    | succ a ia =>
      change rise (L+1) (a+1) + rise (L+1+1) a = choose (L+1+a) a + choose (L+1+a) (a+1)
      rw [ih,ia,Nat.add_comm,show L+1+a = L+(a+1) from by nring [L,a]]
theorem chooseFact (i c : Nat) :
    choose (c+i) i * (fact i * fact c) = fact (c+i) ∧ 0 < choose (c+i) i := by
  refine ⟨?_,choosePos _ _ (Nat.le_add_left _ _)⟩
  rw [← riseChoose,← NatLemmas.mul_assoc]; exact riseFact c i

#print axioms riseFact
#print axioms multiFact
#print axioms pascal
#print axioms partsMem
#print axioms partStep
#print axioms closedForm
#print axioms pole_value
#print axioms pole_nonzero
#print axioms riseChoose
#print axioms chooseFact
end Narayana
