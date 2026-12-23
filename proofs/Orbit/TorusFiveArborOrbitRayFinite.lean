import TorusFiveArborOrbitRayExtend
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
variable {f g:ℕ→(ZMod p)[X]} {P M V:(ZMod p)[X]} {t y:ZMod p}

theorem scale_order (B:P.natDegree≤n)
    (Q:∀j<s,(g j).natDegree≤n+(s-j)) (j:ℕ) (J:j<s):
    (scaled s g P j).natDegree≤(n+1)*(s-j):=by
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  apply (Nat.add_le_add (Q j J) (Nat.mul_le_mul_left _ B)).trans
  rw [show (n+1)*(s-j)=n+(s-j)+(s-j-1)*n by
    conv_lhs=>rw [show s-j=(s-j-1)+1 by omega]
    ring_nf
    omega]

theorem scale_pair (A:P.eval t*y^s=∑j∈range s,(g j).eval t*y^j) (H:0<s):
    (P.eval t*y)^s=∑j∈range s,(scaled s g P j).eval t*(P.eval t*y)^j:=by
  rw [mul_pow,show P.eval t^s=P.eval t^(s-1)*P.eval t by
    rw [←pow_succ,Nat.sub_add_cancel H],mul_assoc,A,Finset.mul_sum]
  apply sum_congr rfl
  intro i I
  have :=mem_range.mp I
  rw [scaled,eval_mul,eval_pow,mul_pow,show s-1=(s-i-1)+i by omega,pow_add]
  ring

theorem finite_curve (H:0<s) (S:s<p) (T:d≤p) (B:P.natDegree≤n)
    (Q:∀j<s,(g j).natDegree≤n+(s-j))
    (E:∀j<d,P*f (j+s)=∑i∈range s,g i*f (j+i)) (N:f 0≠0)
    (Z:∀a<s,∀b<s,delta (cross f f) d a b=0):
    ∃V:(ZMod p)[X],V.natDegree≤n+1 ∧ ∀t y:ZMod p,(f 0).eval t≠0 →
       (P.eval t*y^s=∑j∈range s,(g j).eval t*y^j) →
       (∀j<s,(f j).eval t=y^j*(f 0).eval t) → V.eval t=P.eval t*y:=by
  obtain ⟨v,R,U⟩:=extend (weight_step H E)
  have D:∀a<s,∀b<s,delta (cross v v) d a b=0:=by
    intro a A b B
    rw [same_delta U A B,weight_delta,Z a A b B,mul_zero]
  have C:v 0=f 0:=by rw [U 0 (by omega),weight,pow_zero,one_mul]
  obtain ⟨V,Y,X⟩:=R.collapse H S (scale_order B Q) (by rwa [C]) D T
  refine ⟨V,Y,fun t y K₁ K₂ K₃=>?_⟩
  apply X t _ (by rwa [C]) (scale_pair K₂ H)
  intro j J
  rw [U j (by omega),weight,eval_mul,eval_pow,mul_pow,C,K₃ j J,mul_assoc]

end
end Torus.OrbitRay
