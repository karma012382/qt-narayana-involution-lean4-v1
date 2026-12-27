import WidthSix.Signed
import WidthSix.Charges
import WidthSix.Pool
namespace WidthSix
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def den14 : List Nat := [0,1,2,3,4,5,6,7,9,15,16,22,26,28]
def extras15 : List Nat := [8,10,11,12,13,14,17,18,19,20,21,23,24,25,27]
def common : List Product := rows.map (fun r => (false,r))
def numerator68 : List (Bool × W × Nat) := [
  (false,⟨0,0,0⟩,1),
  (false,⟨1,1,3⟩,1),
  (false,⟨1,1,4⟩,1),
  (false,⟨1,2,2⟩,1),
  (false,⟨1,2,3⟩,1),
  (false,⟨1,3,1⟩,1),
  (false,⟨1,3,2⟩,1),
  (false,⟨1,4,1⟩,1),
  (true,⟨2,2,5⟩,1),
  (true,⟨2,3,4⟩,1),
  (true,⟨2,3,5⟩,1),
  (true,⟨2,4,3⟩,1),
  (true,⟨2,4,4⟩,1),
  (true,⟨2,5,2⟩,1),
  (true,⟨2,5,3⟩,1),
  (true,⟨3,3,8⟩,1),
  (true,⟨3,4,7⟩,1),
  (true,⟨3,4,8⟩,1),
  (false,⟨3,5,5⟩,1),
  (true,⟨3,5,6⟩,1),
  (true,⟨3,5,7⟩,1),
  (true,⟨3,5,8⟩,1),
  (true,⟨3,6,5⟩,1),
  (true,⟨3,6,6⟩,3),
  (true,⟨3,6,7⟩,2),
  (true,⟨3,6,8⟩,1),
  (true,⟨3,7,4⟩,1),
  (true,⟨3,7,5⟩,1),
  (true,⟨3,7,6⟩,2),
  (true,⟨3,7,7⟩,1),
  (true,⟨3,8,3⟩,1),
  (true,⟨3,8,4⟩,1),
  (true,⟨3,8,5⟩,1),
  (true,⟨3,8,6⟩,1),
  (false,⟨4,6,8⟩,1),
  (false,⟨4,6,9⟩,1),
  (false,⟨4,6,10⟩,1),
  (false,⟨4,6,11⟩,1),
  (false,⟨4,7,7⟩,1),
  (false,⟨4,7,8⟩,2),
  (false,⟨4,7,9⟩,1),
  (false,⟨4,7,10⟩,1),
  (false,⟨4,8,6⟩,1),
  (false,⟨4,8,7⟩,2),
  (false,⟨4,8,8⟩,3),
  (false,⟨4,8,9⟩,1),
  (false,⟨4,9,6⟩,1),
  (false,⟨4,9,7⟩,1),
  (false,⟨4,9,8⟩,1),
  (true,⟨4,9,9⟩,1),
  (false,⟨4,10,6⟩,1),
  (false,⟨4,10,7⟩,1),
  (false,⟨4,11,6⟩,1),
  (false,⟨5,9,11⟩,1),
  (false,⟨5,9,12⟩,1),
  (false,⟨5,10,10⟩,1),
  (false,⟨5,10,11⟩,1),
  (false,⟨5,11,9⟩,1),
  (false,⟨5,11,10⟩,1),
  (false,⟨5,12,9⟩,1),
  (true,⟨6,10,13⟩,1),
  (true,⟨6,11,12⟩,1),
  (true,⟨6,11,13⟩,1),
  (true,⟨6,12,11⟩,1),
  (true,⟨6,12,12⟩,1),
  (true,⟨6,13,10⟩,1),
  (true,⟨6,13,11⟩,1),
  (true,⟨7,14,14⟩,1)]

def reduced : List Product := bindL numerator68 (fun t =>
  List.replicate t.2.2 (t.1,⟨t.2.1,extras15,den14⟩))

def slotPartition (r : Row) :=
  decide (r.inside.length = 11 ∧ r.extra.length = 18) &&
    goodSlots (r.extra ++ r.inside)

theorem factorTables :
    every rows slotPartition = true ∧
    den14.map slot = [⟨1,0,0⟩,⟨1,0,1⟩,⟨1,0,2⟩,⟨1,0,3⟩,⟨1,0,4⟩,⟨1,0,5⟩,
      ⟨1,1,0⟩,⟨1,1,1⟩,⟨1,1,2⟩,⟨1,2,0⟩,⟨1,2,1⟩,⟨1,3,0⟩,⟨1,4,0⟩,⟨1,5,0⟩] ∧
    goodSlots (den14 ++ extras15) = true ∧
    numerator68.length = 68 ∧ (uniq (numerator68.map (fun t => t.2.1))).2 = true ∧
    reduced.length = 76 ∧ terms common = 11010048 ∧ terms reduced = 2490368 :=
  by decide +kernel

def combined (p : Bool) := expand p common ++ expand (!p) reduced

theorem combinedShort (p : Bool) : (combined p).length < cap := by
  have u : terms common + terms reduced < cap := by decide +kernel
  have e : (combined p).length =
      (expand p common).length + (expand (!p) reduced).length := by
    rw [combined,← totOne,totCat,totOne,totOne]
  rw [e]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (expansionBound _ _) (expansionBound _ _)) u

theorem combinedSmall (p : Bool) (v : W) (m : v ∈ combined p) : Small v := by
  have x : every common (fun c => smallRow c.2) = true := by decide +kernel
  have y : every reduced (fun c => smallRow c.2) = true := by decide +kernel
  cases mcat.mp m with
  | inl a => exact expansionSmall x a
  | inr b => exact expansionSmall y b

theorem combinedPower (p : Bool) :
    powerSum (combined p) = evalSum p common + evalSum (!p) reduced := by
  rw [← powerExpand,← powerExpand,combined]
  exact totCat _ _ _

theorem clearedPacked :
    evalSum false common + evalSum true reduced =
    evalSum true common + evalSum false reduced := by decide +kernel

theorem clearedIdentity (u : W) :
    coefficient (expand false common) u + coefficient (expand true reduced) u =
    coefficient (expand true common) u + coefficient (expand false reduced) u := by
  have e : powerSum (combined false) = powerSum (combined true) := by
    rewrite [combinedPower,combinedPower, show (!false) = true from rfl, show (!true) = false from rfl]
    exact clearedPacked
  have h := crossCoeffs (combinedShort false) (combinedShort true)
    (combinedSmall false) (combinedSmall true) e u
  rw [coefficient,coefficient,combined,combined,totCat,totCat] at h
  exact h

#print axioms factorTables
#print axioms clearedPacked
#print axioms clearedIdentity
end WidthSix
