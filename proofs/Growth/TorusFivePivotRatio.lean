import TorusFivePivotCount
namespace Torus.Mirror.Pivot
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}


theorem many (B:Finset (F × F)) (big:p<B.card) :
    ∃ c:F,p<2*(B.image (viewAt c)).card:=by
  obtain ⟨c,_,lowest⟩:=exists_min_image univ (energy B) univ_nonempty
  have w:=(sum_le_sum lowest).trans (total B)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at w
  have lt:p*energy B c<2*B.card^2:=by
    apply w.trans_lt
    nlinarith only [Nat.mul_lt_mul_of_pos_left big (by omega:0<B.card)]
  have v:=spread B c
  have pos:0<(B.image (viewAt c)).card:=by
    rw [card_pos,image_nonempty,←card_pos];omega
  refine ⟨c,?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (B.card^2))
  nlinarith only [Nat.mul_lt_mul_of_pos_left lt pos, Nat.mul_le_mul_left p v]

theorem ratio (big:p<S.card^2) (c:F) :
    ∃a∈S,∃b∈S,∃u∈S,∃v∈S,u≠v ∧ (u-v)*c=a-b:=by
  have w : (univ:Finset F).card<(S×ˢS).card:=by rw [card_univ,ZMod.card,card_product,←sq];exact big
  obtain ⟨⟨a,u⟩,h,⟨b,v⟩,g,ne,q⟩:=exists_ne_map_eq_of_card_lt_of_maps_to
    w (f:=viewAt c) (fun _ _=>mem_univ _)
  obtain ⟨ha,hu⟩:=mem_product.mp h
  obtain ⟨hb,hv⟩:=mem_product.mp g
  simp only [viewAt] at q
  exact ⟨b,hb,a,ha,u,hu,v,hv,fun e=>by rw [e] at q;exact ne (Prod.ext (add_right_cancel q) e),
    by linear_combination q⟩

theorem cover (big:p<2*S.card) (x:F) : ∃a∈S,∃b∈S,x=a-b:=by
  have le:=card_le_univ (S∪S.image (fun b=>x+b))
  rw [ZMod.card] at le
  have v:=card_union_add_card_inter S (S.image (fun b=>x+b))
  rw [card_image_of_injective _ (fun b c e=>add_left_cancel e)] at v
  obtain ⟨a,h⟩:=card_pos.mp (by omega:0<(S∩S.image (fun b=>x+b)).card)
  obtain ⟨ha,hb⟩:=mem_inter.mp h
  obtain ⟨b,good,rfl⟩:=mem_image.mp hb
  exact ⟨x+b,ha,b,good,by simp⟩

#print axioms many
#print axioms ratio
#print axioms cover

end
end Torus.Mirror.Pivot
