import TorusFiveArborOrbitRayGaleBranch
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


def bright (F:Board q a (b+1) t) (x y:ZMod 2) (i j:Fin t) (w:ZMod q) (d:ℕ):=
  (sound F x y i j).filter (fun u=>raw F d i x u≠raw F d i y w)

def dim (F:Board q a (b+1) t) (x y:ZMod 2) (i j:Fin t) (w:ZMod q) (d:ℕ):=
  (sound F x y i j).filter (fun u=>¬raw F d i x u≠raw F d i y w)

theorem Rise.dim (C:Rise F x y P i j d w) (I:u∈dim F x y i j w d):
    F.S (j,y,u)∈branch F y i w d:=by
  obtain ⟨U,E⟩:=mem_filter.mp I
  apply in_block.mpr
  apply (Halo.down C.lt _).trans
  rw [pow_succ]
  exact advance (C.near (.inr rfl) (.inl rfl) U C.active)
    ((C.first U).symm.trans (not_not.mp E))

def jump (F:Board q a (b+1) t) (y:ZMod 2) (i j:Fin t) (w u:ZMod q):ℤ:=
  F.h (j,y,u)-F.h (j,y,w)+F.h (i,y,w)

theorem Rise.bright (C:Rise F x y P i j d w) (I:u∈Gale.bright F x y i j w d):
    ((jump F y i j w u:ℤ):ZMod (2^a))∈branch F y i w d:=by
  obtain ⟨U,E⟩:=mem_filter.mp I
  have H:raw F d i x u=raw F d i x w:=
    (by decide:∀r s t:ZMod 2,r≠t → s≠t → r=s) _ _ _ E C.split
  have V:F.h (j,y,u) ≡ F.h (j,y,w) [ZMOD (2^(d+1):ℕ)]:=by
    rw [pow_succ]
    exact advance (C.near (.inr rfl) (.inr rfl) U C.active)
      ((C.first U).symm.trans (H.trans (C.first C.active)))
  apply in_block.mpr
  apply (Halo.down C.lt _).trans
  simpa [jump] using (V.sub (Int.ModEq.refl (F.h (j,y,w)))).add (Int.ModEq.refl (F.h (i,y,w)))

theorem Rise.limit (C:Rise F x y P i j d w):
    (Gale.bright F x y i j w d).card≤(branch F y i w d).card:=by
  apply card_le_card_of_injOn (fun u=>(jump F y i j w u:ZMod (2^a)))
  · intro u I
    exact C.bright I
  intro u I v _ E
  apply unique_y C.toSingle C.mem (mem_filter.mp I).1
  simpa [jump,Board.S] using E

end
end Torus.Duplex.Ridge.Gale
