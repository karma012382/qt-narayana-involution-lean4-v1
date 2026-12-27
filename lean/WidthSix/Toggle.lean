namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false

abbrev Vec := List Nat
abbrev Bits := List Bool

def readV (v : Vec) (i : Nat) : Nat :=
  List.foldr (fun a f j => Nat.casesOn j a f) (fun _ => 0) v i

def toggle (v : Vec) (js : List Nat) (s : Bits) : Bits :=
  List.foldr (fun j f t => match t with
    | [] => []
    | b :: bs => if readV v j = 0 then b :: f bs else (!b) :: bs)
    id js s

theorem togstep (v : Vec) (j : Nat) (js : List Nat) (b : Bool) (bs : Bits) :
    toggle v (j::js) (b::bs) =
      if readV v j = 0 then b::toggle v js bs else (!b)::bs := rfl

def weights29 : List (Nat × Nat) :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,1),
   (1,2),(1,2),(1,2),(1,3),(1,3),(1,4),(2,0),(2,1),(2,1),
   (2,1),(2,2),(2,2),(2,3),(3,0),(3,1),(3,1),(3,2),(4,0),(4,1),(5,0)]

theorem slots29 : weights29.length = 29 := rfl

theorem toggle_twice (v : Vec) (js : List Nat) (s : Bits) :
    toggle v js (toggle v js s) = s := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    cases s with
    | nil => rfl
    | cons b bs =>
      rw [togstep]
      by_cases h : readV v j = 0
      · rw [ite_eq_left h, togstep, ite_eq_left h, ih]
      · rw [ite_eq_right h, togstep, ite_eq_right h]
        cases b <;> rfl

theorem toggle_example :
    toggle [0,0,0,0,0,0,0,1,1] [2,3,4,5,8,9,10,11]
      [false,false,false,false,false,false,false,true] =
      [false,false,false,false,true,false,false,true] := rfl

#print axioms slots29
#print axioms toggle_twice
#print axioms toggle_example
end WidthSix
