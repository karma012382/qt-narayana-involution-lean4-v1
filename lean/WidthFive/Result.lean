import WidthFive.Finite
import WidthFive.Hexagon
import WidthFive.Diagrams
namespace WidthFive

theorem result (n : Nat) (hn : 5 ≤ n) :
    Nonempty (NC n) ∧ Nonempty (Diagram n) ∧ Nonempty (Hex n) ∧
    (∀ s : Box, Valid5 n s → Hex5 n (Ψ5 s) ∧ Ψ5_inv (Ψ5 s) = s ∧ Weighs (Ψ5 s) s) ∧
    (∀ l : Bag, Hex5 n l → Valid5 n (Ψ5_inv l) ∧ Ψ5 (Ψ5_inv l) = l ∧ Weighs l (Ψ5_inv l)) ∧
    (∀ s : Box, Valid5 n s → Valid5 n (Φ5 s) ∧ Φ5 (Φ5 s) = s ∧
        skip (Φ5 s) = mingarc s ∧ mingarc (Φ5 s) = skip s) ∧
    (∀ a : Diagram n, Ψarc_inv (Ψarc a) = a ∧ Φarc (Φarc a) = a ∧
        arcSkip (Φarc a).val = arcMingarc a.val ∧ arcMingarc (Φarc a).val = arcSkip a.val) ∧
    (∀ l : Hex n, Ψarc (Ψarc_inv l) = l) ∧
    (∀ a b, count n a b = count n b a) ∧
    (∀ q t, Narayana n q t = Narayana n t q) := by
  obtain ⟨s⟩ := nonempty n hn
  exact ⟨⟨s⟩,⟨diagram s⟩,⟨toHex s⟩,fun _ h => forward h,fun _ h => backward h,
    fun _ h => exchange h,fun a => ⟨arcLeft a,arcInvolution a,arcExchange a⟩,
    arcRight,countSymm n,narayanaSymm n⟩

#print axioms result
end WidthFive
