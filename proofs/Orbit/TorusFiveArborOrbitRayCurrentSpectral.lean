import TorusFiveArborOrbitRayCurrentMany
namespace Torus.Duplex.Ridge.Current
open Finset
open scoped Classical
noncomputable section
variable {q k d n:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {S T:Finset (ZMod q)} {u v w a b c:ZMod q} {f g h:ZMod q→ZMod q}


variable {α:Type} {A:Finset α}

theorem spectral (r v:α→ZMod q)
    (H:49*q≤100*T.card) (J:49*q≤100*(Tᶜ).card)
    (C:4*q≤5*A.card) (D:∃i∈A,∃j∈A,v i≠v j)
    (I:Set.InjOn r (↑A))
    (E:∀x∈A,close T (hom (v x) (r x))):False:=by
  obtain ⟨i,U,j,V,X⟩:=D
  let δ:=(1-r i)*(1-r j)*(v j-v i)
  have L:δ≠0:=mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (not_identity (E i U)).symm)
      (sub_ne_zero.mpr (not_identity (E j V)).symm))
    (sub_ne_zero.mpr X.symm)
  let f:=fun k=>r k*δ
  have P:Set.InjOn f (↑A):=fun _ H₁ _ H₂ G=>I H₁ H₂ (mul_right_cancel₀ L G)
  refine many H J (S:=A.image f) (by rwa [card_image_of_injOn P]) ?_
  intro x W
  obtain ⟨k,B,rfl⟩:=mem_image.mp W
  apply shifts (E i U) (E j V) (E k B)
  intro x
  simp only [hom,f,δ]
  ring

theorem ratio_inj (U:a≠0) (V:b≠0) (J:(1-a)/a=(1-b)/b):a=b:=by
  have H:=(div_eq_div_iff U V).mp J
  linear_combination -H

end
end Torus.Duplex.Ridge.Current
