import TorusFiveSpinLinear
namespace Torus.Mirror
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

theorem span {R M:F→F} (j:Function.Injective f) (nz:∀t∈V,R t≠0)
    (near:∀t∈V,loss S (lin (R t) (M t) ∘ f)≤e)
    (rank:∃u∈V,∃v∈V,∃w∈V,(R v-R u)*(M w-M u)≠(R w-R u)*(M v-M u))
    (wide:p<k*(V.image R).card) (pe:0<e) (hd:p≤d*S.card) (room:4*d*(k*(4*(12*e)))<p) :
    3*p<4*S.card := by
  obtain ⟨u,hu,v,hv,w,hw,diff⟩:=rank
  have n:=nz u hu
  have bound (t:F) (ht:t∈V) := link_loss n j (near t ht) (near u hu)
  let z:=(R v/R u-1)*(M w-M u)-(R w/R u-1)*(M v-M u)
  have no:z≠0:=by
    intro e
    unfold z at e
    field_simp at e
    apply diff
    linear_combination e
  have sm:cost S z≤8*e:=comm_loss (nz v hv) n (nz w hw) (bound v hv) (bound w hw)
  let g (t:F) := t/R u*z
  have inj:Function.Injective g:=by
    intro r s e
    have q:=mul_right_cancel₀ no e
    exact (div_left_inj₀ n).mp q
  have cheap (v:F) (hv:v∈(V.image R).image g) : cost S v≤12*e := by
    obtain ⟨r,h,rfl⟩:=mem_image.mp hv
    obtain ⟨t,ht,rfl⟩:=mem_image.mp h
    exact scale_loss (nz t ht) n (bound t ht) sm
  apply large no (sm.trans (by omega:8*e≤12*e)) cheap _ (by omega) hd room
  rwa [card_image_of_injective _ inj]
#print axioms span
end
end Torus.Mirror
