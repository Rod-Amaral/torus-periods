import TorusFiveArborOrbitRayMistCloud
namespace Torus.Duplex.Ridge.Mist
open Tide Peel
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}

variable {X Y:ZMod q→ZMod q} {U V:Finset (ZMod q)} {t l:ZMod q}


theorem Cloud.sparse (L:Cloud X U):sparse (listOf X U):=by
  intro p r
  let V:=U.filter (fun x=>act (ray x (X x)) p=r)
  have D:sends (listOf X U) p r⊆listOf X V:=by
    intro g J
    obtain ⟨A,B⟩:=mem_filter.mp J
    obtain ⟨x,I,rfl⟩:=mem_image.mp A
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨I,B⟩,rfl⟩
  apply (card_le_card D).trans
  apply card_image_le.trans
  have E (x) (I:x∈V):= (mem_filter.mp I).2
  have T:V⊆U:=filter_subset _ _
  rcases p with _|y
  · have C:V.card≤1:=by
      apply card_le_one.mpr
      intro x I z J
      have W:=(E x I).trans (E z J).symm
      rwa [ray_top (L.clear x (T I)),ray_top (L.clear z (T J)),Option.some.injEq] at W
    omega
  rcases r with _|z
  · have C (x) (I:x∈V):y=x:=by
      by_contra G
      have H:=E x I
      rw [ray_value (L.clear x (T I)) G] at H
      contradiction
    exact le_trans (card_le_one.mpr (fun x I z J=>(C x I).symm.trans (C z J))) (by decide)
  apply L.line (a:=y+z) (b:= -(y*z)) one_ne_zero T
  intro x I
  rw [one_mul,ray_line (L.clear x (T I)) (E x I),sub_eq_add_neg]

theorem Cloud.thin (L:Cloud X U):thin (listOf X U):=by
  intro g
  let V:=U.filter (fun y=>∃x∈U,x≠y ∧ ray x (X x)/ray y (X y)=g)
  let f:=fun y=>ray y (X y)
  let W:=(off (listOf X U)).filter (fun t=>quot t=g)
  have D:W⊆V.image (fun y=>(g*f y,f y)):=by
    rintro ⟨u,v⟩ J
    obtain ⟨A,B⟩:=mem_filter.mp J
    obtain ⟨R,N⟩:=mem_filter.mp A
    obtain ⟨C,E⟩:=mem_product.mp R
    obtain ⟨x,I,rfl⟩:=mem_image.mp C
    obtain ⟨y,Y,rfl⟩:=mem_image.mp E
    have H:x≠y:=fun e=>N (by simp [e])
    change ray x (X x)/ray y (X y)=g at B
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨Y,x,I,H,B⟩,?_⟩
    rw [←B]
    simp [f]
  refine (card_le_card D).trans (card_image_le.trans ?_)
  by_cases C:V.Nonempty
  · obtain ⟨a,b,c,d,H⟩:=chart.exists' g
    have A (y) (J:y∈V):c≠0 ∧ c*X y=(a-d)*y+b:=by
      obtain ⟨I,x,P,N,E⟩:=mem_filter.mp J
      exact ray_product (L.clear x P) (L.clear y I) N (by rwa [E])
    obtain ⟨y,J⟩:=C
    exact L.line (A y J).1 (filter_subset _ _) (fun z I=>(A z I).2)
  rw [not_nonempty_iff_eq_empty.mp C,card_empty]
  omega

end
end Torus.Duplex.Ridge.Mist
