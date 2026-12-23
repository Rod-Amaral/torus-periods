import TorusFiveArborOrbitRayCairnPiece
namespace Torus.Duplex.Ridge.Cairn
open Gale (Rise Visit clean)
open Halo (price)
open Flare
open Halo (block in_block)
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}

theorem burden (C:Rise F x y P i j d w):
    (Gale.clean F y P i j w d).card+
    ((sound F x y i i).card+(retain F x y P i j).card)≤(vault F y (live F y P)).card:=by
  let T:=Gale.clean F y P i j w d
  let X:=T.image (fun l=>F.S (l,y,0))
  let Y:=(sound F x y i i).image (fun u=>F.S (i,y,u))
  let Z:=(retain F x y P i j).image (fun u=>F.S (j,y,u))
  have A:X⊆stash F y (live F y P):=by
    intro r U
    obtain ⟨k,K,rfl⟩:=mem_image.mp U
    exact mem_filter.mpr ⟨mem_univ _,.inl ⟨k,(Crest.member.mp (mem_filter.mp K).1).1,rfl⟩⟩
  have B:Y⊆stash F y (live F y P):=by
    intro r U
    obtain ⟨v,V,rfl⟩:=mem_image.mp U
    apply stash_old
    exact pool_all F y P i v (fun _ _ H=>
      (C.toSingle.static (mem_filter.mp V).2.1 H).symm ▸ C.toSingle.mem)
  have D:Z⊆rescue F y (live F y P):=by
    intro r U
    obtain ⟨v,V,rfl⟩:=mem_image.mp U
    exact mem_filter.mpr ⟨mem_univ _,x,P,i,j,d,w,C,Subset.refl _,v,V,rfl⟩
  have H:Disjoint X Y:=by
    apply disjoint_left.mpr
    intro r U R
    obtain ⟨k,K,rfl⟩:=mem_image.mp U
    obtain ⟨v,V,E⟩:=mem_image.mp R
    exact (Crest.member.mp (mem_filter.mp K).1).2.1
      (C.toSingle.static (mem_filter.mp V).2.1 E.symm)
  have L:Disjoint X Z:=by
    apply disjoint_left.mpr
    intro r U R
    obtain ⟨k,K,rfl⟩:=mem_image.mp U
    obtain ⟨v,V,E⟩:=mem_image.mp R
    have Q:F.h (k,y,0) ≡ F.h (j,y,v) [ZMOD (2^a:ℕ)]:=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp E.symm
    exact (mem_filter.mp K).2 ((baseEq C.lt.le Q).trans
      (C.near (.inr rfl) (.inl rfl) (mem_filter.mp V).1 C.active))
  have M:Disjoint Y Z:=by
    apply disjoint_left.mpr
    intro r U R
    obtain ⟨u,Q,rfl⟩:=mem_image.mp U
    obtain ⟨v,_,E⟩:=mem_image.mp R
    exact C.ne.symm (C.toSingle.static (mem_filter.mp Q).2.1 E)
  have E:(X ∪ (Y ∪ Z)).card≤(vault F y (live F y P)).card:=card_le_card (union_subset (A.trans (subset_union_left))
    (union_subset (B.trans subset_union_left) (D.trans subset_union_right)))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨H,L⟩),card_union_of_disjoint M] at E
  have I:Set.InjOn (fun u=>F.S (i,y,u)) (↑(sound F x y i i)):=
    fun _ U _ _ G=>unique_y C.toSingle C.toSingle.mem U G
  have J:Set.InjOn (fun u=>F.S (j,y,u)) (↑(retain F x y P i j)):=
    fun _ U _ _ G=>unique_y C.toSingle C.mem (mem_filter.mp U).1 G
  unfold X Y Z at E
  rwa [card_image_of_injective _ (F.bin_inj C.xy.symm 0),
    card_image_of_injOn I,card_image_of_injOn J] at E

end
end Torus.Duplex.Ridge.Cairn
