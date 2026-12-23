import TorusFiveArborOrbitRayEmberSlope
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

theorem hit_sum (p:Spot q):∑x:F,(hit p x).card=q:=by
  simpa [hit,ZMod.card] using sum_card_fiberwise_eq_card_filter (univ:Finset F) univ
    (fun x=>slopeAt p (x,x^2))

theorem angle_size (Q:17≤q) (O:outside p):2*q≤5*(angles p).card:=by
  have V (x:F):2≤(hit p x).card+(if x∈tangent p then 1 else 0)+
      2*(if x∈angles p then 1 else 0):=by
    by_cases A:x∈angles p
    · rw [ite_eq_left A];omega
    by_cases T:x∈tangent p
    · have B:¬clear (pivot p x):=fun E=>A (mem_filter.mpr ⟨mem_univ _,E⟩)
      unfold clear at B
      push Not at B
      obtain ⟨v,U⟩:=B
      have P:=card_pos.mpr (show (hit p x).Nonempty from ⟨v,hit_mem O U⟩)
      rw [ite_eq_left T];omega
    have E:=hit_size O A T
    omega
  have L:=sum_le_sum (s:=univ) (fun x _=>V x)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,sum_add_distrib,sum_add_distrib,hit_sum,
    ←mul_sum,←sum_filter,←sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at L
  have M:=tangent_size p
  omega

end
end Torus.Duplex.Dusk
