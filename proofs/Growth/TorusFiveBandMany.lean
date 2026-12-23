import TorusFiveBandWeights
namespace Torus.Duplex.Density
open Finset
variable {a b d m n k p q t j r l X Y C:ℕ}

open Filter Chebyshev Real

theorem many : ∃ N:ℕ,2≤N ∧ ∀ (X n d c C:ℕ) (S:Finset ℕ),
    N≤n → n≤X → X≤C*n → 50≤d → 1≤c → d+c≤100 →
    (∀ p:ℕ,p.Prime → d*n<100*p → 100*p≤(d+c)*n → p∈S) →
    c*X.primeCounting ≤ 128*C*S.card := by
  obtain ⟨M,mp,H⟩ := thresholds
  refine ⟨2*M,by omega,?_⟩
  intro X n d c C S low nx xc dlow cp last inc
  let y : ℝ := d*(n:ℝ)/100
  let z : ℝ := ((d:ℝ)+c)*n/100
  have real1 : (M:ℝ)≤y := by
    have := Nat.mul_le_mul_right n dlow
    have H : 100*M ≤ d*n := by omega
    unfold y;rw [le_div_iff₀ (by norm_num: (0:ℝ)<100),mul_comm]
    exact_mod_cast H
  have real2 : y≤z := by unfold y z;gcongr;linarith
  have real3 : z≤(n:ℝ) := by
    have h := Nat.mul_le_mul_right n last
    unfold z;rw [div_le_iff₀ (by norm_num:(0:ℝ)<100),mul_comm (n:ℝ)]
    exact_mod_cast h
  have real4 : (n:ℝ) ≤ X := by exact_mod_cast nx
  have W := bound_weight (X:=X) ((by positivity:0≤(M:ℝ)).trans real1)
    real2 (real3.trans real4) S (by
      intro p hp a b
      apply inc p hp
      · unfold y at a
        rw [div_lt_iff₀ (by norm_num:(0:ℝ)<100),mul_comm (p:ℝ)] at a
        exact_mod_cast a
      unfold z at b
      rw [le_div_iff₀ (by norm_num:(0:ℝ)<100),mul_comm (p:ℝ)] at b
      exact_mod_cast b)
  have a := (H y real1).2.1
  have b := (H z (real1.trans real2)).1
  have nr : (0:ℝ) ≤ n := by positivity
  have cpos : (1:ℝ) ≤ c := by exact_mod_cast cp
  have r : 8*(c:ℝ)*n ≤ 1000*S.card*log X := by
    have f : (c:ℝ)*n ≥ n := le_mul_of_one_le_left nr cpos
    have g : 1000*z-1000*y=10*(c:ℝ)*n := by unfold y z;ring
    linarith
  have top := (H X (real1.trans (real2.trans (real3.trans real4)))).2.2
  rw [Nat.floor_natCast] at top
  have ex : (X:ℝ) ≤ C*(n:ℝ) := by exact_mod_cast xc
  have xl : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have K : (c:ℝ)*X.primeCounting ≤ 128*C*S.card := by
    apply le_of_mul_le_mul_right _ (Real.log_pos xl)
    have h := mul_le_mul_of_nonneg_left top (by positivity:0≤(c:ℝ))
    have l := mul_le_mul_of_nonneg_left ex (by positivity:0≤(c:ℝ))
    have k := mul_le_mul_of_nonneg_left r (by positivity:0≤(C:ℝ))
    have j : 0≤(C:ℝ)*c*n := by positivity
    linarith
  exact_mod_cast K

#print axioms many
end Torus.Duplex.Density
