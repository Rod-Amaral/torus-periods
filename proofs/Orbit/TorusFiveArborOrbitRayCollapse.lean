import TorusFiveArborOrbitRayDerivative
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
variable {f g:ℕ→(ZMod p)[X]} {P M V:(ZMod p)[X]} {t y:ZMod p}

theorem Follows.interpolate (H:Follows s g f) (S:0<s) (U:s<p)
    (Q:∀j<s,(g j).natDegree≤n*(s-j))
    (N:f 0≠0) (Z:∀a<s,∀b<s,delta (fun u v=>f u*f v) d a b=0) (L:d≤p):
    ∃V:(ZMod p)[X],V.natDegree≤n ∧ ∀t:ZMod p,(f 0).eval t≠0 →
       V.eval t * (f 0).eval t=(f p).eval t:=by
  obtain ⟨μ,E⟩:=polynomial_ratio N (H.symm Z L)
  obtain ⟨V,D,T⟩:=power_curve S U (H.monic N E) Q
  refine ⟨V,D,fun t _=>?_⟩
  have K₁:=E 0
  rw [zero_add] at K₁
  rw [K₁,eval_mul,T]

theorem Follows.eval (H:Follows s g f)
    (A:y^s=∑j∈range s,(g j).eval t*y^j)
    (E:∀j<s,(f j).eval t=y^j*(f 0).eval t):
    ∀j,(f j).eval t=y^j*(f 0).eval t:=by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih=>
    by_cases J:j<s
    · exact E j J
    rw [←Nat.sub_add_cancel (le_of_not_gt J),H _,eval_finsetSum,pow_add,A,
      Finset.mul_sum,sum_mul]
    apply sum_congr rfl
    intro i I
    have :=mem_range.mp I
    rw [eval_mul,ih _ (by omega),pow_add]
    ring

theorem Follows.collapse (H:Follows s g f) (S:0<s) (U:s<p)
    (Q:∀j<s,(g j).natDegree≤n*(s-j))
    (N:f 0≠0) (Z:∀a<s,∀b<s,delta (fun u v=>f u*f v) d a b=0) (L:d≤p):
    ∃V:(ZMod p)[X],V.natDegree≤n ∧ ∀t y:ZMod p,(f 0).eval t≠0 →
       (y^s=∑j∈range s,(g j).eval t*y^j) →
       (∀j<s,(f j).eval t=y^j*(f 0).eval t) → V.eval t=y:=by
  obtain ⟨V,D,T⟩:=H.interpolate S U Q N Z L
  refine ⟨V,D,fun t y B A E=>?_⟩
  apply mul_right_cancel₀ B
  rw [T t B,H.eval A E p,ZMod.pow_card]

end
end Torus.OrbitRay
