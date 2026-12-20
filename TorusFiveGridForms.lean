import TorusFiveGridUniform
import TorusFiveGridCurve

/-! The two geometric obstructions suffice on a grid with any choice of origin. -/
namespace Torus.Five.Profile.Form
open Torus.Five.Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {M : Grid} {A : ℤ} {f : K → Row}

theorem grid_curved (ht : Safe M)
    (G : Form) (pr : G.InGrid M f)
    (ha : A = 2 ∨ A = -2) (B : K)
    (base : ∀ i, radius (f i) = 1 ∧ center (f i) = (A:K)*i^2 + B*i) : False := by
  have unit : (A:K) ≠ 0 := by rcases ha with rfl|rfl <;> decide +kernel
  let z := -B/(2*(A:K))
  let C := rep ((A:K)*z^2+B*z)
  have e : 2*(A:K)*z = -B := mul_div_cancel₀ _ (mul_ne_zero (by decide) unit)
  apply (ht.shift (rep z) C unit).no_parabola (G.curve z A C ha)
  intro i _ _ h hh r hr
  obtain ⟨tagged,flipped,hm,_⟩ := signs ha hh hr
  obtain ⟨val,pt⟩ := pr (pos z i) _ tagged
  apply ht.congr (pt _ flipped) (G.adjust z i h r ha hh hr)
  apply resize unit
  rw [val,(base _).1,(base _).2,hm,mul_one]
  unfold C pos
  rw [cast_rep,Int.cast_add,Int.cast_pow]
  linear_combination (i:K)*e

theorem grid_excluded (ht : Safe M)
    (G : Form) (pr : G.InGrid M f)
    (h : Fits f) (z : f 0 = 0) : False := by
  obtain ⟨A,B,q,r⟩ := shape h z
  rcases q with ⟨rfl,rfl⟩|rfl|rfl
  · exact ht.no_straight G.flat (G.straight pr (by simpa using r))
  · exact grid_curved ht G pr (A:=2) (Or.inl rfl) B (by simpa using r)
  exact grid_curved ht G pr (A:= -2) (Or.inr rfl) B (by simpa using r)

set_option maxHeartbeats 4500000 in
theorem grid_forbidden (ht : Safe M) (G : Form) (pr : G.InGrid M f) (law : Fits f) : False := by
  choose g u init pos rad using fun i => rescale (f 0) (f i)
  let C := rep (center (f 0))
  let A := rep (radius (f 0))
  have an : (A:K) ≠ 0 := by unfold A;rw [cast_rep];exact nonzero _
  have ok : Fits g := by
    intro s sn t
    apply minor (law ((A:K)*s) (mul_ne_zero an sn) ((C:K)+A*t))
    intro i
    have e : weight (g i) (s*i+t) = weight (f i) ((A:K)*s*i+((C:K)+A*t)) := by
      have sc : ∀ r w z : Row, ∀ b : Bool, ∀ y : K, center w = center r+radius r*center z →
          multiplier b*radius w=radius r*radius z →
          weight z y=weight w (center r+radius r*y) := by
        decide +kernel
      rw [sc _ _ _ _ _ (pos i) (rad i)]
      simp only [C,A,cast_rep]
      congr 1
      ring
    exact e.le
  apply grid_excluded (ht.shift 0 C an) (G.normalized u g C A) _ ok (init 0 rfl)
  intro i h hh
  have five : (5:K) = 0 := by decide
  constructor
  · simp [normalized,five]
  intro r hr
  obtain ⟨ok,flip,off,e⟩ := orient_rule (u i) hh hr
  obtain ⟨ey,p⟩ := pr i (orientTag (u i) h) ok
  apply ht.congr (p _ flip)
  · apply Int.modEq_iff_dvd.mpr
    have q := five_dvd (r*arm h*orientRate (u i)-orientSign (u i) h r*arm (orientTag (u i) h)) (by
      push_cast
      exact sub_eq_zero.mpr e.symm)
    obtain ⟨k,hk⟩ := q
    refine ⟨k*G.R i,?_⟩
    simp only [normalized,zero_add]
    linear_combination 5*G.R i*hk
  apply resize an
  simp only [C,A,cast_rep,ey,off,pos i]
  linear_combination (h:K)*rad i

#print axioms grid_forbidden
end Torus.Five.Profile.Form
