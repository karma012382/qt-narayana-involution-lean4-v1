import WidthSix.Switch
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def same (x : Atom) := decide (odd (mate x).bits = odd x.bits)
def twist (p : Bool) (v : Vec) := if p then reflect v else v
def put (x : Atom) (v : Vec) : State := ⟨x,reserve x v⟩
def M (z : State) : State := put (mate z.x) (twist (same z.x) (free z.x z.v))

theorem sameMate {x : Atom} (h : Legal x) : same (mate x) = same x := by
  unfold same
  rw [(mateOK h).2.2]
  cases odd x.bits <;> cases odd (mate x).bits <;> rfl

theorem twistFull (p : Bool) {v : Vec} (h : Full v) : Full (twist p v) := by
  cases p
  · exact h
  · exact tabFull _

theorem twistTwice (p : Bool) {v : Vec} (h : Full v) : twist p (twist p v) = v := by
  cases p
  · rfl
  · exact refRef h

theorem twistW (p : Bool) (v : Vec) : weight (twist p v) = turn p (weight v) := by
  cases p
  · rfl
  · exact refW v

theorem putOK {x : Atom} (h : Legal x) (v : Vec) : OK (put x v) :=
  ⟨h,tabFull _,assigned _ _⟩

theorem putScore {x : Atom} (h : Legal x) (v : Vec) :
    score (put x v) = add (raw x) (weight v) := by
  change add x.r.base (weight (reserve x v)) = _
  rw [reserveW h,← plusA]; rfl

theorem Mok {z : State} (h : OK z) : OK (M z) := putOK (mateOK h.1).1 _

theorem Mput {x : Atom} {v : Vec} (h : Full v) :
    M (put x v) = put (mate x) (twist (same x) v) := by
  change put (mate x) (twist (same x) (free x (reserve x v))) = _
  rw [released x h]

theorem unpack {z : State} (h : OK z) : put z.x (free z.x z.v) = z := by
  rw [put,reserved h.2.1 h.2.2]

theorem Minv {z : State} (h : OK z) : M (M z) = z := by
  have f : Full (free z.x z.v) := tabFull _
  change M (put (mate z.x) (twist (same z.x) (free z.x z.v))) = z
  rw [Mput (twistFull _ f),sameMate h.1,(mateOK h.1).2.2,twistTwice _ f,unpack h]

theorem Mscore {z : State} (h : OK z) : score (M z) = turn (same z.x) (score z) := by
  have k := putScore h.1 (free z.x z.v)
  rw [unpack h] at k
  rw [M,putScore (mateOK h.1).1,twistW,mateWeight h.1,k,turn_add]
  rfl

theorem Morient {z : State} (h : OK z) : orient (M z) = flip (orient z) := by
  unfold orient
  rw [Mscore h]
  change turn (odd (mate z.x).bits) (turn (same z.x) _) = _
  unfold same
  cases odd (mate z.x).bits <;> cases odd z.x.bits <;> rfl

theorem depth (z : State) : (orient z).d = (score z).d := by
  unfold orient; cases odd z.x.bits <;> rfl

theorem Mdepth {z : State} (h : OK z) : (score (M z)).d = (score z).d := by
  rw [← depth,Morient h]; exact depth z

#print axioms Minv
#print axioms Morient
#print axioms Mdepth
end WidthSix
