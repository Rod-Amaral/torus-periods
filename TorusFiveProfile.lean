import TorusFiveRules

/-! Four overlapping quadruples of 2,2,1 rows constrain their centers. -/
namespace Torus.Five.Profile
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev Row := Fin 10

def center (r : Row) : K := (r.val/2:ℕ)
def radius (r : Row) : K := (1+r.val%2:ℕ)
def weight (r : Row) (y : K) : ℕ :=
  if y = center r then 1
  else if y = center r+radius r ∨ y = center r-radius r then 2 else 0

def test4 (a b c d : ℕ) : Bool :=
  a == 0 || b == 0 || c == 0 || d == 0 ||
    (a < 2 && d < 2) || (b < 2 && c < 2)

def test (a b c : Row) : Bool :=
  ([1,2,3,4] : List K).all fun s =>
    ([0,1,4] : List K).all fun t =>
      test4 (weight 0 t) (weight a (s+t)) (weight b (s*2+t)) (weight c (s*3+t))

def code (a b c d : Row) := a.val+10*b.val+100*c.val+1000*d.val
def accepted : List ℕ := [0,262,848,2206,2620,4088,4664,6022,6446,8480,8804]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem check : ∀ a b c d : Row, test a b c = true → test b d a = true →
    test c a d = true → test d c b = true → code a b c d ∈ accepted := by
  decide +kernel

#print axioms check
end Torus.Five.Profile
