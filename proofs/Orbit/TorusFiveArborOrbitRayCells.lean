import TorusFiveArborOrbitRayMatch
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

variable [Fintype I] {d:(ZMod 3)→F} {g:(ZMod 3)→Fin t}

theorem unused (H:Rainbow 3 (3^(b+1)) f w) (A:3≤Fintype.card I)
    (B:∀c,Thin f w c (d c) (g c)) (V:∀i∈U,w i∉univ.image g):
    (heavy U w).card≤3*3^b:=by
  have E (i:I) (X:i∈U) (c:F):slope f c i≠d c:=by
    intro Q
    exact V i X (mem_image.mpr ⟨c,mem_univ _,((B c).mark i Q).symm⟩)
  have D:(heavy U w).image (axis b f)⊆
      cells (d 1) (d 2) (d 0) ×ˢ (univ:Finset (ZMod (3^b))):=by
    intro x X
    obtain ⟨i,J,rfl⟩:=mem_image.mp X
    have W:=E i (mem_filter.mp J).1
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,W 1,W 2,?_⟩,mem_univ _⟩
    change 2*slope f 1 i-slope f 2 i≠d 0
    rw [show 2*slope f 1 i-slope f 2 i=slope f 0 i by unfold slope;ring]
    exact W 0
  have Q:Set.InjOn (axis b f) (heavy U w:Set I):=fun _ X _ _=>heavy_match H A X
  rw [←card_image_of_injOn Q]
  apply (card_le_card D).trans
  rw [card_product,card_univ,ZMod.card]
  exact Nat.mul_le_mul_right _ (cell_max _ _ _)

theorem marked (B:∀c,Thin f w c (d c) (g c)):
    (univ.filter fun i=>w i∈univ.image g).card≤(univ.image g).card+3:=by
  let T:=univ.image g
  let U:=univ.filter fun i=>w i∈T
  change U.card≤T.card+3
  by_cases J:∀c,g c=g 0
  · have E:T.card≤1:=card_le_one.mpr (by
      intro x X y Y
      obtain ⟨u,_,rfl⟩:=mem_image.mp X
      obtain ⟨v,_,rfl⟩:=mem_image.mp Y
      exact (J u).trans (J v).symm)
    exact ((B 0).twice U T (fun i D=>(mem_filter.mp D).2)).trans (by omega)
  have A (z:Fin t):(fibre univ w z).card≤2:=by
    by_cases Y:∀c,g c=z
    · exact (J (fun c=>(Y c).trans (Y 0).symm)).elim
    push Not at Y
    obtain ⟨c,C⟩:=Y
    exact (B c).minor C.symm
  have Q:=sum_le_card_nsmul T (fun z=>(fibre univ w z).card) 2 (fun z _=>A z)
  unfold fibre at Q
  rw [sum_card_fiberwise_eq_card_filter,smul_eq_mul] at Q
  have D:T.card≤3:=by simpa using (card_image_le (s:=(univ:Finset F)) (f:=g))
  change U.card≤T.card+3
  unfold U
  omega

end Torus.Near.Trit
