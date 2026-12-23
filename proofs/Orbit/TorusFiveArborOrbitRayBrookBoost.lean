import TorusFiveArborOrbitRayBrookRates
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


theorem Strong.translations (L:Strong B K) (N:x≠0) (I:trn x∈B^16):
    q≤K^44*(steps B 144).card:=by
  have C:0∈steps B 16:=step.mpr (by rw [trn_zero];exact L.identity 16)
  have D:1<(steps B 16).card:=one_lt_card.mpr ⟨x,step.mpr I,0,C,N⟩
  have O:1∈rates B:=mem_image.mpr ⟨1,mem_filter.mpr ⟨L.identity 2,rfl⟩,slope_one⟩
  have V:min q ((steps B 16).card*(rates B).card)≤2*(steps B 144).card:=by
    apply Rain.frame _ _ (steps B 24) _ C D O (fun _ A _ U _ W=>L.products A U W)
    intro a A b U c W d R e E f H
    rw [step,←trn_mul,←trn_mul]
    have C₁:=power_mul (B:=B) (m:=96) (n:=48) (power_mul (B:=B) (m:=48) (n:=48) (L.minus A U) (L.minus W R)) (L.minus E H)
    exact C₁
  have H:=L.big
  have J:q≤K^43*min q ((steps B 16).card*(rates B).card):=by
    rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
      ((L.stabilize none).trans (Nat.mul_le_mul_left _ L.slope_count))
  exact J.trans ((Nat.mul_le_mul_left _ V).trans
    (by rw [show K^44=K^43*K by ring,mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))))

end
end Torus.Duplex.Ridge.Brook
