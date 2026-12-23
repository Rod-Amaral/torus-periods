import TorusFiveArborOrbitRayGaleClean
namespace Torus.Duplex.Ridge.Gale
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


def branch (F:Board q a (b+1) t) (y:ZMod 2) (i:Fin t) (w:ZMod q) (d:ℕ):=
  block a (d+1) (F.h (i,y,w))

theorem Rise.charged (C:Rise F x y P i j d w):
    branch F y i w d⊆stash F y (live F y P):=by
  intro r R
  have B:¬F.h (i,x,w) ≡ F.h (i,y,w) [ZMOD (2^(d+1):ℕ)]:=
    fun E=>C.split (digitEq (by decide:0<2) (Nat.lt_succ_self d) E)
  have E:=in_block.mp R
  refine mem_filter.mpr ⟨mem_univ _,.inr ⟨d+1,C.lt,⟨i,w,E.symm⟩,?_⟩⟩
  intro k v V
  by_contra Z
  have K:i≠k:=fun e=>Z (e ▸ C.toSingle.mem)
  have H:¬F.h (k,y,v) ≡ F.h (i,y,w) [ZMOD (q^b:ℕ)]:=by
    intro G
    exact Z (present.mpr ((C.other.transfer (G.trans (C.other w)) (by have :=C.big;omega)) 0))
  have xy:=C.xy
  have Q:=chase ((C.here w).trans (C.other w).symm) H
    (u:=w) (w:=v) (n:=q^(b+1+1))
  exact (F.ok (i,y,w) (k,y,v) (i,x,w) (by simp [K]) (by simp [xy.symm]) (by simp [xy.symm])
    (chase (V.trans E) B) (flip Q)).2.1 rfl

theorem Rise.reserve (C:Rise F x y P i j d w):
    (clean F y P i j w d).card+(branch F y i w d).card≤(stash F y (live F y P)).card:=by
  let T:=clean F y P i j w d
  let X:=T.image (fun l=>F.S (l,y,0))
  have H:X⊆stash F y (live F y P):=by
    intro r U
    obtain ⟨k,K,rfl⟩:=mem_image.mp U
    exact mem_filter.mpr ⟨mem_univ _,.inl ⟨k,(Crest.member.mp (mem_filter.mp K).1).1,rfl⟩⟩
  have D:Disjoint X (branch F y i w d):=by
    apply disjoint_left.mpr
    intro r U R
    obtain ⟨k,K,rfl⟩:=mem_image.mp U
    have B:=in_block.mp R
    exact (mem_filter.mp K).2 ((Halo.down C.lt.le _).symm.trans (baseEq (Nat.le_succ d) B))
  have L:=card_le_card (union_subset H C.charged)
  rw [card_union_of_disjoint D] at L
  unfold X at L
  rwa [card_image_of_injective _ (F.bin_inj C.xy.symm 0)] at L

end
end Torus.Duplex.Ridge.Gale
