import TorusFiveArborOrbitRayPlanar
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

variable [Fintype I] {d:(ZMod 3)→F} {g:(ZMod 3)→Fin t}

theorem full_axis (H:Rainbow 3 3 f w) (A:9≤Fintype.card I) (D:4≤(rich univ w 2).card):
    univ.image (axis 0 f)=univ:=by
  let V:=heavy univ w
  have P:Set.InjOn (axis 0 f) (V:Set I):=fun _ X _ _=>heavy_match H (by omega) X
  have Y:=enough (univ:Finset I) w
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card]
  by_cases J:V=univ
  · rw [←J,card_image_of_injOn P,J,card_univ]
    exact A
  obtain ⟨i,_,X⟩:=not_subset.mp (show ¬univ⊆V from fun E=>J (Subset.antisymm (subset_univ _) E))
  have L:axis 0 f i∉V.image (axis 0 f):=by
    intro N
    obtain ⟨j,K,E⟩:=mem_image.mp N
    exact X (heavy_match H (by omega) K E ▸ K)
  have Q:=card_le_card (image_mono (f:=axis 0 f) (subset_univ (insert i V)))
  rw [image_insert,card_insert_of_notMem L,card_image_of_injOn P] at Q
  unfold V at Q
  omega

theorem full_plane (H:Rainbow 3 3 f w) (A:9≤Fintype.card I) (D:4≤(rich univ w 2).card):
    Form 0 t (Fintype.card I):=by
  by_contra Z
  obtain ⟨i,j,Y,E,Q⟩:=collide H Z 1
  have K:=strip_small (b:=0) H Y E Q
  have R (u:F):∃l:I,axis 0 f l=((slope f 1 i,u),0):=by
    have X:((slope f 1 i,u),0)∈univ.image (axis 0 f):=by rw [full_axis H A D];exact mem_univ _
    obtain ⟨l,_,J⟩:=mem_image.mp X
    exact ⟨l,J⟩
  choose v V using R
  have G:Function.Injective v:=by
    intro u z B
    have M:=(V u).symm.trans ((congrArg (axis 0 f) B).trans (V z))
    exact congrArg (fun r=>r.1.2) M
  have W:univ.image v⊆strip f 1 (slope f 1 i):=by
    intro l L
    obtain ⟨u,_,rfl⟩:=mem_image.mp L
    exact mem_part.mpr ⟨mem_univ _,congrArg (fun r=>r.1.1) (V u)⟩
  have C:=(card_le_card W).trans K
  rw [card_image_of_injective _ G,card_univ,ZMod.card] at C
  omega

end Torus.Near.Trit
