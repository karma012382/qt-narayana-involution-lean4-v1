import WidthFour.Arcs
namespace WidthFour

@[instance_reducible] def goodDec (s : Box) : Decidable (Good s) := by unfold Good; infer_instance
@[instance_reducible] def clearDec (l : Bag) : Decidable (Clear l) := by unfold Clear Free; infer_instance
@[instance_reducible] def partDec (n : Nat) (s : Arcs) : Decidable (Partition n s) :=
  by unfold Partition; infer_instance

def through (k : Nat) (fn : Nat → Nat) : Nat :=
  Nat.rec (fn 0) (fun i acc => acc + fn (i+1)) k

end WidthFour
