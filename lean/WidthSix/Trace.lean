import WidthSix.Exchange
namespace WidthSix
set_option genSizeOf false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Trace
def radixV : Nat := 154742504910672534362390528
theorem radixV_ok : radixV = 8^29 := rfl
def squeeze (v : Vec) := v.foldr (fun n k => n+8*k) 0
def rowNo (r : Row) := rank r rows
def start (s : Box) :=
  let z := encode s
  rowNo z.x.r + 64*radixV*(squeeze z.v + radixV*squeeze (reflect z.v))

def bitsOf (m : Nat) : Bits :=
  (seq 18).map (fun i => decide (m / 2^i % 2 = 1))
def maskValue (f : Nat → Nat) (x : Atom) :=
  List.foldr (fun j g s => match s with
    | [] => 0
    | b::bs => if b then 8 ^ (f j) + g bs else g bs)
    (fun _ => 0) x.r.extra x.bits
def face (x : Atom) :=
  rowNo x.r + 64 * (maskValue id x + radixV*maskValue mirror x)
def card (x y : Atom) :=
  face x + 64*radixV*radixV*(face y + 64*radixV*radixV*
    (if odd x.bits = odd y.bits then 1 else 0))

def powers := rows.map (fun r => r.extra.map (fun j => 8^j))
def firstPower (r u : Nat) :=
  (pick [] powers r).foldr (fun p z => if u/p%8 = 0 then z else p) 0

def stepCode (w z : Nat) :=
  let K := radixV
  let A := 64*K
  let F := A*K
  let stop := F*K
  let status := z / stop
  let i := w % F
  let o := w / F % F
  let mirrorNeeded := w / F / F
  if status ≠ 0 ∨ z % A ≠ i % A then 2*stop else
    let v := z / A % K - i % A / 64
    let vr := z / F - i / A
    let u := (if mirrorNeeded = 1 then vr else v) + o % A / 64
    let ur := (if mirrorNeeded = 1 then v else vr) + o / A
    let p := firstPower (o%64) u
    let out := o%A + A*(u + K*ur)
    if p = 0 then out + stop
    else if o / 64 / p % 8 = 0 then out + 64*p else out - 64*p

def replay (s : Box) (rev : List Nat) := rev.foldr stepCode (start s)
def finish (s : Box) := start s + 64*radixV*radixV*radixV

#print axioms stepCode
#print axioms card
#print axioms replay
end Trace
end WidthSix
