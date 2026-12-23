import TorusFivePivotReach
namespace Torus.Mirror.Pivot
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

theorem stretch {a b r s:F} (ha:a≠0) (hb:b≠0)
    (A:loss S (link a b r s)≤2*e) (z:F) :
    cost S (a/b*z)≤cost S z+4*e := by
  let j:=link a b r s
  have v:loss S (j ∘ shift z)≤cost S z+2*e:=(triangle S (shift_inj z) (f:=j)
    (h:=j ∘ shift z) (fun _=>rfl)).trans (by unfold cost j;omega)
  have eq (x:F) : shift (a/b*z) (j x)=(j ∘ shift z) x:=by
    simp only [Function.comp_apply,j,link,shift];ring
  exact (compare S (link_inj ha hb r s) eq).trans (by change loss S (link a b r s) + loss S (j ∘ shift z) ≤ _;omega)

theorem span {R M:F→F} (j:Function.Injective f) (nz:∀t∈V,R t≠0)
    (near:∀t∈V,loss S (lin (R t) (M t) ∘ f)≤e)
    (rank:∃u∈V,∃v∈V,∃w∈V,(R v-R u)*(M w-M u)≠(R w-R u)*(M v-M u))
    (wide:p<(V.image R).card^2) (room:512*e<S.card) :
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
  let q (t:F):=t/R u
  let W:=(V.image R).image q
  have big:p<W.card^2:=by
    have it:Function.Injective q:=fun _ _ h=>(div_left_inj₀ n).mp h
    unfold W
    rwa [card_image_of_injective _ it]
  have pay (a:F) (ha:a∈W) (x:F) : cost S (a*x)≤cost S x+4*e:=by
    obtain ⟨r,h,rfl⟩:=mem_image.mp ha
    obtain ⟨t,ht,rfl⟩:=mem_image.mp h
    exact stretch (nz t ht) n (bound t ht) x
  apply global big no (e:=16*e) _ (by omega)
  intro a ha b hb
  rw [mul_assoc]
  have:=pay b hb z
  exact (pay _ ha _).trans (by omega)

#print axioms span

end
end Torus.Mirror.Pivot
