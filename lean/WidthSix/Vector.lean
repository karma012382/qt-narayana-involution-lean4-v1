import WidthSix.Sum
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def seq (n : Nat) : List Nat := Nat.rec [] (fun _ xs => 0::xs.map Nat.succ) n
def ix := seq 29
def tab (f : Nat → Nat) : Vec := ix.map f
def Full (v : Vec) := v.length = 29
def mirror (j : Nat) := readV rho j
def reflect (v : Vec) := tab (fun i => readV v (mirror i))
def value (f : Nat → Nat) : W :=
  ⟨total ix f, total ix (fun j => f j * (slot j).a), total ix (fun j => f j * (slot j).b)⟩
def weight (v : Vec) := value (readV v)

theorem mapmap {A B C : Type} (xs : List A) (f : A → B) (g : B → C) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons _) ih

theorem memMap {A B : Type} {x : B} {xs : List A} {f : A → B} :
    x ∈ xs.map f ↔ ∃ a, a ∈ xs ∧ f a = x := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons a xs ih =>
    change x ∈ f a::xs.map f ↔ _
    constructor
    · intro h
      cases mcons h with
      | inl e => exact ⟨a,.head _,e.symm⟩
      | inr e =>
        obtain ⟨b,m,t⟩ := ih.mp e
        exact ⟨b,.tail _ m,t⟩
    · rintro ⟨b,m,t⟩
      cases mcons m with
      | inl e => cases e; cases t; exact .head _
      | inr e => exact .tail _ (ih.mpr ⟨_,e,t⟩)

theorem inSeq {i n : Nat} : i ∈ seq n ↔ i < n := by
  induction n generalizing i with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact (Nat.not_succ_le_zero _ h).elim
  | succ n ih =>
    change i ∈ 0::(seq n).map Nat.succ ↔ _
    constructor
    · intro h
      cases mcons h with
      | inl e => cases e; exact Nat.zero_lt_succ _
      | inr e =>
        obtain ⟨j,m,rfl⟩ := memMap.mp e
        exact Nat.succ_lt_succ (ih.mp m)
    · intro h
      cases i with
      | zero => exact .head _
      | succ i => exact .tail _ (memMap.mpr ⟨_,ih.mpr (Nat.le_of_succ_le_succ h),rfl⟩)

theorem tabRead (f : Nat → Nat) {i : Nat} (h : i ∈ ix) : readV (tab f) i = f i := by
  suffices ∀ n f i, i < n → readV ((seq n).map f) i = f i from this 29 f i (inSeq.mp h)
  intro n
  induction n with
  | zero => intro _ _ e; exact (Nat.not_succ_le_zero _ e).elim
  | succ n ih =>
    intro f i e
    cases i with
    | zero => rfl
    | succ i =>
      change readV (((seq n).map Nat.succ).map f) i = f (i+1)
      rw [mapmap]
      exact ih (fun x => f x.succ) i (Nat.le_of_succ_le_succ e)

theorem readTab (v : Vec) (h : Full v) : tab (readV v) = v := by
  suffices ∀ n (w : Vec), w.length = n → (seq n).map (readV w) = w from this 29 v h
  intro n
  induction n with
  | zero =>
    intro w e
    cases w
    · rfl
    · cases e
  | succ n ih =>
    intro w e
    cases w with
    | nil => cases e
    | cons a w =>
      change a::(((seq n).map Nat.succ).map (readV (a::w))) = _
      rw [mapmap]
      exact congrArg (List.cons a) (ih w (Nat.succ.inj e))

theorem mapEq {A B : Type} (xs : List A) {f g : A → B}
    (e : ∀ i, i ∈ xs → f i = g i) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x::xs.map f = g x::xs.map g
    rw [e x (.head _),ih (fun i h => e i (.tail _ h))]

theorem tabEq {f g : Nat → Nat} (e : ∀ i, i ∈ ix → f i = g i) : tab f = tab g :=
  mapEq ix e
theorem tabFull (f : Nat → Nat) : Full (tab f) := mapLength ix f

theorem vecEq {v u : Vec} (hv : Full v) (hu : Full u)
    (h : ∀ i, i ∈ ix → readV v i = readV u i) : v = u :=
  (readTab v hv).symm.trans ((tabEq h).trans (readTab u hu))

theorem ixUnique : Unique ix := (uniqOK ix).2 (by decide +kernel)
theorem wEq {v u : W} (d : v.d = u.d) (a : v.a = u.a) (b : v.b = u.b) : v = u := by
  cases v; cases u; dsimp only at d a b; cases d; cases a; cases b; rfl

theorem valueEq {f g : Nat → Nat} (h : ∀ j, j ∈ ix → f j = g j) : value f = value g :=
  by
    unfold value
    rw [totEq ix h,
        totEq ix (f := fun j => f j * (slot j).a) (g := fun j => g j * (slot j).a)
          (fun j hj => congrArg (· * (slot j).a) (h j hj)),
        totEq ix (f := fun j => f j * (slot j).b) (g := fun j => g j * (slot j).b)
          (fun j hj => congrArg (· * (slot j).b) (h j hj))]

theorem weightTab (f : Nat → Nat) : weight (tab f) = value f :=
  valueEq (fun _ h => tabRead _ h)

def mirrorTest (j : Nat) := decide (mirror j < 29 ∧ mirror (mirror j) = j ∧
    slot (mirror j) = flip (slot j))
theorem mirrorTable : every ix mirrorTest = true := by decide +kernel
theorem mirrorLaw {j : Nat} (h : j ∈ ix) :
    mirror j ∈ ix ∧ mirror (mirror j) = j ∧ slot (mirror j) = flip (slot j) := by
  have d : mirror j < 29 ∧ mirror (mirror j) = j ∧ slot (mirror j) = flip (slot j) :=
    of_decide_eq_true (eAll mirrorTable h)
  exact ⟨inSeq.mpr d.1,d.2⟩
theorem refRef {v : Vec} (h : Full v) : reflect (reflect v) = v := by
  refine Eq.trans (tabEq ?_) (readTab v h)
  intro i hi
  change readV (tab _) (mirror i) = _
  rw [tabRead _ (mirrorLaw hi).1,(mirrorLaw hi).2.1]

theorem refW (v : Vec) : weight (reflect v) = flip (weight v) := by
  rw [reflect,weightTab]
  apply wEq <;> dsimp only [weight,flip,value] <;> apply reindex ixUnique mirror (fun _ h => ⟨(mirrorLaw h).1,(mirrorLaw h).2.1⟩)
  · intro i _; rfl
  · intro i hi; rw [(mirrorLaw hi).2.2]; rfl
  · intro i hi; rw [(mirrorLaw hi).2.2]; rfl

#print axioms refRef
#print axioms refW
#print axioms inSeq
end WidthSix
