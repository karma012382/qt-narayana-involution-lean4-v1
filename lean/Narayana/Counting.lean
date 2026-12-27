import Narayana.Points

namespace Narayana
open WidthFour WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

@[instance_reducible] def riseDec : (v : Nat) → (xs : List Nat) → Decidable (Rise v xs)
  | _, [] => isTrue trivial
  | v, x::xs => @instDecidableAnd (v ≤ x) (Rise x xs) (Nat.decLe v x) (riseDec x xs)
@[instance_reducible] def climbDec : (v : Nat) → (ps : List Nat) → (H : Nat) → Decidable (Climb v ps H)
  | v, [], H => Nat.decLe v H
  | v, p::ps, H => @instDecidableAnd (v ≤ p) (Climb p ps H) (Nat.decLe v p) (climbDec p ps H)
@[instance_reducible] def belowDec : (xs ps : List Nat) → Decidable (Below xs ps)
  | [], [] => isTrue trivial
  | [], _::_ => isFalse (fun h => h)
  | _::_, [] => isFalse (fun h => h)
  | x::xs, p::ps => @instDecidableAnd (x < p) (Below xs ps) (Nat.decLt x p) (belowDec xs ps)
attribute [local instance] riseDec climbDec belowDec
@[instance_reducible] def goodDec (r m : Nat) (s : Pt) : Decidable (Good r m s) := by
  unfold Good; infer_instance
attribute [local instance] goodDec

def points (r m : Nat) : List Pt :=
  sift (fun s => decide (Good r m s))
    (bindL (vectors r (m+1)) fun xs => (vectors r (m+1)).map (Pt.mk xs))

theorem vectorsUnique (k m : Nat) : Unique (vectors k m) := by
  induction k with
  | zero => exact .cons (fun e => by cases e) .nil
  | succ k ih =>
    change Unique (bindL (seq (m+1)) (fun a => (vectors k m).map (List.cons a)))
    apply ubind (seqUnique _)
    · intro a
      exact mapUnique ih _ (fun _ _ _ _ e => (List.cons.inj e).2)
    · intro a b v ha hb
      obtain ⟨_,_,p⟩ := memMap.mp ha
      obtain ⟨_,_,q⟩ := memMap.mp hb
      exact (List.cons.inj (p.trans q.symm)).1

theorem pointsUnique (r m : Nat) : Unique (points r m) := by
  apply siftUnique
  apply ubind (vectorsUnique _ _)
  · intro xs
    exact mapUnique (vectorsUnique _ _) _ (fun _ _ _ _ e => congrArg Pt.ps e)
  · intro a b s ha hb
    obtain ⟨_,_,p⟩ := memMap.mp ha
    obtain ⟨_,_,q⟩ := memMap.mp hb
    exact congrArg Pt.xs (p.trans q.symm)

theorem climbTop {v : Nat} {ps : List Nat} {H : Nat} (c : Climb v ps H) : v ≤ H := by
  induction ps generalizing v with
  | nil => exact c
  | cons p ps ih => exact Nat.le_trans c.1 (ih c.2)
theorem climbBound {v : Nat} {ps : List Nat} {H : Nat} (c : Climb v ps H) (j : Nat)
    (h : j < ps.length) : readV ps j ≤ H := by
  induction ps generalizing v j with
  | nil => exact (Nat.not_succ_le_zero _ h).elim
  | cons p ps ih =>
    cases j with
    | zero => exact climbTop c.2
    | succ j => exact ih c.2 j (Nat.le_of_succ_le_succ h)
theorem belowBound {xs ps : List Nat} {H : Nat} (b : Below xs ps)
    (h : ∀ j, j < ps.length → readV ps j ≤ H) (j : Nat) (l : j < xs.length) : readV xs j ≤ H := by
  induction xs generalizing ps j with
  | nil => exact (Nat.not_succ_le_zero _ l).elim
  | cons x xs ih =>
    cases ps with
    | nil => cases b
    | cons p ps =>
      cases j with
      | zero => exact Nat.le_trans (Nat.le_of_lt b.1) (h 0 (Nat.zero_lt_succ _))
      | succ j => exact ih b.2 (fun j k => h (j+1) (Nat.succ_lt_succ k)) j (Nat.le_of_succ_le_succ l)

theorem pointsMem {r m : Nat} {s : Pt} : s ∈ points r m ↔ Good r m s := by
  constructor
  · intro h; exact of_decide_eq_true (siftMem.mp h).2
  · intro g
    refine siftMem.mpr ⟨?_,decide_eq_true g⟩
    obtain ⟨lx,lp,_,c,b⟩ := g
    have hp := climbBound c
    have hx := belowBound b hp
    have ix := vectorsIn hx
    have ip := vectorsIn hp
    rw [lx] at ix
    rw [lp] at ip
    exact mbind.mpr ⟨s.xs,ix,memMap.mpr ⟨s.ps,ip,rfl⟩⟩

def coeff (r m a b : Nat) : Nat :=
  total (points r m) (fun s => if skip s = a ∧ mingarc m s = b then 1 else 0)

def Narayana (r m q t : Nat) : Nat :=
  total (points r m) (fun s => q ^ skip s * t ^ mingarc m s)

def Exchanges (r m : Nat) (F : Pt → Pt) : Prop :=
  ∀ s, Good r m s → Good r m (F s) ∧ F (F s) = s ∧ skip (F s) = mingarc m s ∧ mingarc m (F s) = skip s

theorem hitSwap {u v a b p q : Nat} (e : p = v) (k : q = u) :
    (if u=a ∧ v=b then 1 else 0 : Nat) = (if p=b ∧ q=a then 1 else 0) := by
  rw [e,k]
  by_cases h : u = a ∧ v = b
  · rw [ite_eq_left h,ite_eq_left (And.intro h.2 h.1)]
  · rw [ite_eq_right h,ite_eq_right (fun t : v = b ∧ u = a => h ⟨t.2,t.1⟩)]

theorem exchangeSums {r m : Nat} {F : Pt → Pt} (h : Exchanges r m F) :
    (∀ a b, coeff r m a b = coeff r m b a) ∧ (∀ q t, Narayana r m q t = Narayana r m t q) := by
  have ok : ∀ s, s ∈ points r m → F s ∈ points r m ∧ F (F s) = s := fun s hs =>
    ⟨pointsMem.mpr (h s (pointsMem.mp hs)).1,(h s (pointsMem.mp hs)).2.1⟩
  constructor
  · intro a b
    apply reindex (pointsUnique r m) F ok
    intro s hs
    have g := h s (pointsMem.mp hs)
    exact hitSwap g.2.2.1 g.2.2.2
  · intro q t
    apply reindex (pointsUnique r m) F ok
    intro s hs
    have g := h s (pointsMem.mp hs)
    rw [g.2.2.1,g.2.2.2,Nat.mul_comm]

theorem riseConst (js : List Nat) : Rise 0 (js.map (fun _ => 0)) := by
  induction js with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.le_refl _,ih⟩
theorem climbConst (m : Nat) (js : List Nat) : Climb 1 (js.map (fun _ => 1)) (m+1) := by
  induction js with
  | nil => exact Nat.succ_le_succ (Nat.zero_le _)
  | cons _ _ ih => exact ⟨Nat.le_refl _,ih⟩
theorem belowConst (js : List Nat) : Below (js.map (fun _ => 0)) (js.map (fun _ => 1)) := by
  induction js with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.zero_lt_succ _,ih⟩

theorem present (r m : Nat) : Good r m ⟨tab r (fun _ => 0),tab r (fun _ => 1)⟩ :=
  ⟨tabFull _ _,tabFull _ _,riseConst _,climbLe (Nat.zero_le _) (climbConst m _),belowConst _⟩

#print axioms pointsMem
#print axioms pointsUnique
#print axioms exchangeSums
#print axioms present
end Narayana
