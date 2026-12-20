import TorusFiveRebase

/-! No family of five lifted 2,2,1 rows survives the midpoint restrictions. -/
namespace Torus.Five.Profile.Form
open Torus.Pencil Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t A : ℤ} {f : K → Row}

theorem curved (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0)
    (G : Form) (pr : G.Placed T d a b t f)
    (ha : A = 2 ∨ A = -2) (B : K)
    (base : ∀ i, radius (f i) = 1 ∧ center (f i) = (A:K)*i^2 + B*i) : False := by
  have unit : (A:K) ≠ 0 := by rcases ha with rfl|rfl <;> decide +kernel
  let z := -B/(2*(A:K))
  let C := rep ((A:K)*z^2+B*z)
  have e : 2*(A:K)*z = -B := mul_div_cancel₀ _ (mul_ne_zero (by decide) unit)
  apply Curve.no_curve ht small (a:=a+5^(d+1)*(b*C)) (t:=t+5*rep z)
    (b:=b*A) (by rw [Int.cast_mul];exact mul_ne_zero bn unit) (G.curve z A C ha)
  intro i _ _ h hh r hr
  obtain ⟨tagged,flipped,hm,_⟩ := signs ha hh hr
  obtain ⟨val,pt⟩ := pr (pos z i) _ tagged
  apply rebase (pt _ flipped) (G.adjust z i h r ha hh hr)
  apply resize unit
  rw [val,(base _).1,(base _).2,hm,mul_one]
  unfold C pos
  rw [cast_rep,Int.cast_add,Int.cast_pow]
  linear_combination (i:K)*e

theorem excluded (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0)
    (G : Form) (pr : G.Placed T d a b t f)
    (h : Fits f) (z : f 0 = 0) : False := by
  obtain ⟨A,B,q,r⟩ := shape h z
  rcases q with ⟨rfl,rfl⟩|rfl|rfl
  · exact no_uniform ht small bn G.flat (G.uniform pr (by simpa using r))
  · exact curved ht small bn G pr (A:=2) (Or.inl rfl) B (by simpa using r)
  exact curved ht small bn G pr (A:= -2) (Or.inr rfl) B (by simpa using r)

#print axioms excluded
end Torus.Five.Profile.Form
