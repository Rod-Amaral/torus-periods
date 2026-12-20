import TorusFiveBinaryCouple

/-! Compact witnesses of two common finite parameters or a short odd cycle. -/
namespace Torus.BinaryCases.Geo
variable {p : ℕ}

abbrev Root (p : ℕ) := ZMod p → ZMod p
abbrev Chord (p : ℕ) := ZMod p → ZMod p → ZMod p → ZMod p

def quad (a b d t : ZMod p) := a*t^2+b*t+d
def rp (a b d : ZMod p) : Root p := fun x => x^2 - quad a b d x
def rh (a b d : ZMod p) : Root p := fun x => x^3 - a*x^2 - b*x - d

def front (a b d : ZMod p) : Chord p :=
  fun x y t => quad a b d t - (x+y)*t + x*y
def back (a b d : ZMod p) : Chord p :=
  fun x y t => t^2 - quad a b d x - (a*(x+y)+b)*(t-x)
def side (a b d : ZMod p) : Chord p :=
  fun x y t => a+b*t+d*t^2-(x+y)+x*y*t

def AtMostOne (R : Root p) := ∀ x y, R x = 0 → R y = 0 → x = y
def Paint (R : Root p) (L : Chord p) :=
  ∃ g : ZMod p → Bit, ∀ x y t, x ≠ y → R x ≠ 0 → R y ≠ 0 → L x y t = 0 → g x ≠ g y

def part4 (n i : ℕ) := (n >>> (4*i)) % 16
def get (p n i : ℕ) : ZMod p := (part4 n i : ℕ)

def collision (R : Root p) (n : ℕ) : Bool :=
  let x := get p n 1
  let y := get p n 2
  decide (x ≠ y ∧ R x = 0 ∧ R y = 0)

def tri (R : Root p) (L : Chord p) (n : ℕ) : Bool :=
  let x := get p n 1
  let y := get p n 2
  let z := get p n 3
  decide (x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ R x ≠ 0 ∧ R y ≠ 0 ∧ R z ≠ 0 ∧
    L x y (get p n 4) = 0 ∧ L y z (get p n 5) = 0 ∧ L z x (get p n 6) = 0)

def pent (R : Root p) (L : Chord p) (n : ℕ) : Bool :=
  let x := get p n 1
  let y := get p n 2
  let z := get p n 3
  let w := get p n 4
  let u := get p n 5
  decide (x ≠ y ∧ y ≠ z ∧ z ≠ w ∧ w ≠ u ∧ u ≠ x ∧
    R x ≠ 0 ∧ R y ≠ 0 ∧ R z ≠ 0 ∧ R w ≠ 0 ∧ R u ≠ 0 ∧
    L x y (get p n 6) = 0 ∧ L y z (get p n 7) = 0 ∧ L z w (get p n 8) = 0 ∧
    L w u (get p n 9) = 0 ∧ L u x (get p n 10) = 0)

def verifyP (a b d : ZMod p) (n : ℕ) : Bool :=
  match part4 n 0 with
  | 0 => decide (a = 0)
  | 1 => collision (rp a b d) n
  | 3 => tri (rp a b d) (front a b d) n
  | 4 => tri (rp a b d) (back a b d) n
  | 5 => pent (rp a b d) (front a b d) n
  | _ => pent (rp a b d) (back a b d) n

def verifyH (a b d : ZMod p) (n : ℕ) : Bool :=
  match part4 n 0 with
  | 0 => decide (d = 0)
  | 1 => collision (rh a b d) n
  | _ => tri (rh a b d) (side a b d) n

abbrev Test (p : ℕ) := ZMod p → ZMod p → ZMod p → ℕ → Bool
def rowOK (test : Test p) (a b keys : ℕ) :=
  (List.range p).all fun d => test a b d (keys >>> (44*d))

def Verified (test : Test p) := ∀ a b d, ∃ n, test a b d n = true

end Torus.BinaryCases.Geo
