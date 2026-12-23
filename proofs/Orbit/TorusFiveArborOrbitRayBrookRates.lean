import TorusFiveArborOrbitRayBrookPower
namespace Torus.Duplex.Ridge.Brook
set_option maxRecDepth 8000
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


def steps (B:Finset (G q)) (n:ℕ):Finset F:=univ.filter (fun x=>trn x∈B^n)

def rates (B:Finset (G q)):Finset F:=(stay B none).image Rivulet.slope

theorem step: x∈steps B n ↔ trn x∈B^n:=by simp [steps]

theorem Strong.slope_count (L:Strong B K):
    (stay B none).card≤(steps B 16).card*(rates B).card:=by
  let V:=stay B none
  let f:=fun r=>V.filter (fun g=>Rivulet.slope g=r)
  have E:∑r∈rates B,(f r).card=V.card:=by
    refine Eq.trans (sum_card_fiberwise_eq_card_filter V (rates B) Rivulet.slope) ?_
    exact congrArg card (filter_true_of_mem (fun g I=>mem_image_of_mem Rivulet.slope I))
  change V.card≤_
  rw [mul_comm,←smul_eq_mul,←E]
  apply sum_le_card_nsmul
  intro r R
  obtain ⟨g,I,rfl⟩:=mem_image.mp R
  obtain ⟨M,N⟩:=mem_filter.mp I
  have H:fixes g:=N
  have A (u:G q) (J:u∈f (Rivulet.slope g)):u*g⁻¹=trn (bias (u*g⁻¹)):=by
    obtain ⟨O,Y⟩:=mem_filter.mp J
    have U:fixes u:=(mem_filter.mp O).2
    exact (U.mul H.inv).trn (by rw [slope_mul U H.inv,slope_inv H,Y,mul_inv_cancel₀ H.ne])
  apply card_le_card_of_injOn (fun u=>bias (u*g⁻¹))
  · intro u J
    apply step.mpr
    rw [←A u J]
    exact L.lift (power_mul (mem_filter.mp (mem_filter.mp J).1).1 (L.reverse M)) (by decide)
  intro u U v D C
  exact mul_right_cancel ((A u U).trans ((congrArg trn C).trans (A v D).symm))

set_option maxRecDepth 3500 in
theorem Strong.products (L:Strong B K) (I:x∈steps B 16) (J:y∈rates B) (K:z∈rates B):
    x*y*z∈steps B 24:=by
  obtain ⟨u,U,rfl⟩:=mem_image.mp J
  obtain ⟨v,V,rfl⟩:=mem_image.mp K
  obtain ⟨A,C⟩:=mem_filter.mp U
  obtain ⟨D,E⟩:=mem_filter.mp V
  rw [step,←trn_conj (show fixes v from E),←trn_conj (show fixes u from C)]
  have F₁:=L.conjugate D (L.conjugate A (step.mp I))
  exact F₁

theorem Strong.minus (L:Strong B K) (I:x∈steps B 24) (J:y∈steps B 24):
    trn (x-y)∈B^48:=by
  rw [sub_eq_add_neg,←trn_mul,←trn_inv]
  have F₁:=power_mul (B:=B) (m:=24) (n:=24) (step.mp I) (L.reverse (m:=24) (step.mp J))
  exact F₁

end
end Torus.Duplex.Ridge.Brook
