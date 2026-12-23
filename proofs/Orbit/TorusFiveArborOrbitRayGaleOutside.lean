import TorusFiveArborOrbitRayGaleRise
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


theorem Rise.outside (C:Rise F x y P i j d w) (I:k≠i) (J:k≠j):
    ¬F.h (k,x,w) ≡ F.h (i,y,w) [ZMOD (2^d:ℕ)]:=by
  intro H
  have xy:=C.xy
  have X:tag F d i x w=tag F d i y w:=
    Classical.byContradiction (fun e=>C.split ((switch x y _ _ xy).mp e))
  have Y:tag F d j x w=tag F d j y w:=by
    by_contra Z
    have B:raw F d j x w=raw F d j y w:=(switch x y _ _ xy).mp Z
    exact C.split ((C.first C.active).trans (B.symm.trans (C.second C.active C.active).symm))
  have T:tag F d i y w≠tag F d j y w:=by
    rw [←X]
    exact (switch x y _ _ xy).mpr (C.first C.active)
  by_cases E:tag F d i y w=tag F d k x w
  · have R:=C.near (z:=x) (z':=y) (.inl rfl) (.inl rfl) C.active C.active
    exact (F.ok (i,y,w) (i,x,w) (k,x,w) (by simp [xy.symm]) (by simp [I.symm])
      (by simp [I.symm]) (align R H X.symm E) (vertical _ _ _ _)).1 rfl
  have E':tag F d j y w=tag F d k x w:=
    (by decide:∀r s t:ZMod 2,r≠s → r≠t → s=t) _ _ _ T E
  have R:=C.near (z:=x) (z':=y) (.inr rfl) (.inr rfl) C.active C.active
  have B:=C.near (z:=y) (z':=y) (.inl rfl) (.inr rfl) C.active C.active
  exact (F.ok (j,y,w) (j,x,w) (k,x,w) (by simp [xy.symm]) (by simp [J.symm])
    (by simp [J.symm]) (align R (H.trans B) Y.symm E') (vertical _ _ _ _)).1 rfl

end
end Torus.Duplex.Ridge.Gale
