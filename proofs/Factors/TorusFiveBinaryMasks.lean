import TorusFiveBinaryCompress

/-! A finite transversal test. Bits encode the 16 long and 16 short directions. -/
namespace Torus.BinaryThree.Test16

def rayL (x y t : ℕ) := 16*t+(x+t*y)%16
def rayS (x y t : ℕ) := 256+32*t+(y+2*t*x)%32

def bits (x y : ℕ) : ℕ := (List.range 16).foldr
  (fun t m => 2^(rayL x y t) ||| 2^(rayS x y t) ||| m) 0

def step (x : ℕ) := if 8 ≤ x then 4 else if 4 ≤ x then 2 else 1
def parent (x : ℕ) := if 8 ≤ x then x-8 else if 4 ≤ x then x-4 else 0
def read (w x : ℕ) := (w >>> (5*x))%32
def opts (w x : ℕ) := (List.range (32/step x)).map
  fun k => k*step x + (read w (parent x))%step x

def fail : List ℕ → ℕ → ℕ → ℕ → Bool
  | [],_,_,_ => false
  | x::xs,w,p,q => (opts w x).all fun y =>
    let b := bits x y
    ((q &&& b) != 0) || fail xs (w ||| (y <<< (5*x))) (p ||| b) (q ||| (p &&& b))

def columns : List ℕ := [8,4,12,2,10,6,14,9,5,13,3]
def test (u : ℕ) := fail columns (u <<< 5) (bits 0 0 ||| bits 1 u) (bits 0 0 &&& bits 1 u)

end Torus.BinaryThree.Test16
