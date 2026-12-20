import TorusFiveRealized

/-! Normalize the first output row by a vertical translation and a unit. -/
namespace Torus.Five.Profile.Form
open Torus.Pencil Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t : ℤ} {f : K → Row}

def orientTag (u : Bool) (h : ℤ) := if u then -h else h
def orientRate (u : Bool) : ℤ := if u then 2 else 1
def orientSign (u : Bool) (h r : ℤ) := if u ∧ h=1 then -r else r
def multiplier (u : Bool) : K := if u then -1 else 1

theorem orient_rule (u : Bool) {h r : ℤ} (hh : tag h) (hr : r = 1 ∨ r = -1) :
    tag (orientTag u h) ∧ (orientSign u h r = 1 ∨ orientSign u h r = -1) ∧
    (orientTag u h:K) = h*multiplier u ∧
    (orientSign u h r:K)*arm (orientTag u h) = (r:K)*arm h*orientRate u := by
  cases u <;> rcases hh with rfl|rfl|rfl <;> rcases hr with rfl|rfl <;>
    unfold tag <;> decide +kernel

theorem rescale : ∀ i j : Row, ∃ r : Row, ∃ u : Bool,
    (i=j → r=0) ∧ center j = center i + radius i*center r ∧
    multiplier u * radius j = radius i*radius r := by
  decide +kernel

theorem nonzero : ∀ i, radius i ≠ 0 := by decide +kernel

def normalized (G : Form) (u : K → Bool) (g : K → Row) (C A : ℤ) : Form where
  X := G.X
  R i := orientRate (u i)*G.R i
  unit i := by
    rw [Int.cast_mul]
    exact mul_ne_zero (by cases u i <;> decide +kernel) (G.unit i)
  Y i h :=
    let v := rep (center (g i)+h*radius (g i))
    v+5*next (G.Y i (orientTag (u i) h)) C A v

theorem impossible (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0)
    (G : Form) (pr : G.Placed T d a b t f) : False := by
  choose g u init pos rad using fun i => rescale (f 0) (f i)
  let C := rep (center (f 0))
  let A := rep (radius (f 0))
  have an : (A:K) ≠ 0 := by unfold A;rw [cast_rep];exact nonzero _
  apply (G.normalized u g C A).no_rows ht small (a:=a+5^(d+1)*(b*C))
    (b:=b*A) (t:=t+5*0) (by rw [Int.cast_mul];exact mul_ne_zero bn an) _ (init 0 rfl)
  intro i h hh
  have five : (5:K) = 0 := by decide
  constructor
  · simp [normalized,five]
  intro r hr
  obtain ⟨ok,flip,off,e⟩ := orient_rule (u i) hh hr
  obtain ⟨ey,p⟩ := pr i (orientTag (u i) h) ok
  apply rebase (p _ flip)
  · apply Int.modEq_iff_dvd.mpr
    have q := five_dvd (r*arm h*orientRate (u i)-orientSign (u i) h r*arm (orientTag (u i) h)) (by
      push_cast
      exact sub_eq_zero.mpr e.symm)
    obtain ⟨k,hk⟩ := q
    refine ⟨k*G.R i,?_⟩
    simp only [normalized]
    linear_combination 5*G.R i*hk
  apply resize an
  simp only [C,A,cast_rep,ey,off,pos i]
  linear_combination (h:K)*rad i

#print axioms impossible
end Torus.Five.Profile.Form
