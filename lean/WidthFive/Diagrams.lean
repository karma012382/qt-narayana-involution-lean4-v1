import WidthFive.MakeArcs
import WidthFive.ReadArcs
import WidthFive.Bijection
import WidthFive.Ranks
namespace WidthFive
attribute [local irreducible] Ψ5 Ψ5_inv Φ5 links coords ranked

def arcMingarc (a : Arcs) := ranked (coords a)
def toNC {n : Nat} (a : Diagram n) : NC n :=
  let p := readArcs a.val a.property.1
  ⟨coords a.val,p.1,p.2.2.1.symm.trans a.property.2⟩
def diagram {n : Nat} (s : NC n) : Diagram n :=
  let p := makeArcs s.val s.property.1
  ⟨links s.val,p.1,p.2.2.1.trans s.property.2⟩

theorem readDiagram {n : Nat} (s : NC n) : toNC (diagram s) = s :=
  subEq (makeArcs _ s.property.1).2.1
theorem writeDiagram {n : Nat} (a : Diagram n) : diagram (toNC a) = a :=
  subEq (readArcs _ a.property.1).2.1

def Ψarc {n : Nat} (a : Diagram n) : Hex n := toHex (toNC a)
def Ψarc_inv {n : Nat} (l : Hex n) : Diagram n := diagram (fromHex l)
def Φarc {n : Nat} (a : Diagram n) := Ψarc_inv (mirror (Ψarc a))

theorem arcLeft {n : Nat} (a : Diagram n) : Ψarc_inv (Ψarc a) = a := by
  unfold Ψarc Ψarc_inv
  rw [leftInverse,writeDiagram]

theorem arcRight {n : Nat} (l : Hex n) : Ψarc (Ψarc_inv l) = l := by
  unfold Ψarc Ψarc_inv
  rw [readDiagram,rightInverse]

theorem arcWeight {n : Nat} (a : Diagram n) :
    wtQ (Ψarc a).val = arcSkip a.val ∧ wtT (Ψarc a).val = arcMingarc a.val := by
  have p := (forward (toNC a).property).2.2
  exact ⟨p.2.1.trans (readArcs _ a.property.1).2.2.2.symm,
    p.2.2.trans (ranking _ (toNC a).property.1).symm⟩

theorem arcInvolution {n : Nat} (a : Diagram n) : Φarc (Φarc a) = a := by
  unfold Φarc
  rw [arcRight]
  exact arcLeft a

theorem arcExchange {n : Nat} (a : Diagram n) :
    arcSkip (Φarc a).val = arcMingarc a.val ∧
    arcMingarc (Φarc a).val = arcSkip a.val := by
  have p := arcWeight (Φarc a)
  have t : Ψarc (Φarc a) = mirror (Ψarc a) := arcRight _
  rw [t] at p
  exact ⟨p.1.symm.trans ((reflectQ _).trans (arcWeight a).2),
         p.2.symm.trans ((reflectT _).trans (arcWeight a).1)⟩

#print axioms arcLeft
#print axioms arcRight
#print axioms arcInvolution
#print axioms arcExchange
end WidthFive
