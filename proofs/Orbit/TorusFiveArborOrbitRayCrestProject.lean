import TorusFiveArborOrbitRayCrestScale
namespace Torus.Duplex.Ridge.Crest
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


variable {m:Fin t}

theorem Pair.active (S:Pair F x y P i j) (I:l∈rest F y P i j) (H:k=i ∨ k=j)
    (E:F.S (l,y,u)=F.S (k,y,v)):v∈(still F x y i)ᶜ:=by
  apply mem_compl.mpr
  intro B
  have N:k≠l:=by intro z;subst k; have M:=member.mp I;tauto
  have xy:=S.xy
  exact (F.ok (k,y,v) (k,x,v) (l,y,u) (by simp [xy.symm]) (by simp [N]) (by simp [N])
    (Fair.turned E.symm) (Fair.twin (S.static H B).symm)).1 rfl

theorem Pair.project (S:Pair F x y P i j) (I:l∈rest F y P i j) (H:k=i ∨ k=j)
    (J:m=i ∨ m=j) (N:k≠m) (E:F.S (l,y,u)=F.S (k,y,v)):
    u∈(still F x y i).image (Current.hom v (scale F y k m l)):=by
  have L:=member.mp I
  have A:l≠k:=by intro z;subst k;tauto
  have R:=S.separate L.1 (S.base H) A
  have D:=S.separate (S.base J) (S.base H) N.symm
  let θ:=(u-v)/(tail F y l 0-tail F y k 0)
  let w:=v+(tail F y m 0-tail F y k 0)*θ
  refine mem_image.mpr ⟨w,?_,?_⟩
  · by_contra Z
    have G:=S.moving H J N (mem_compl.mpr Z)
    have xy:=S.xy
    apply (F.ok (k,y,v) (l,y,u) (k,x,w) (by simp [A.symm]) (by simp [xy.symm])
      (by simp [A]) (Fair.twin E.symm) ?_).2.1 rfl
    apply Fair.ray (c:=θ) (((S.regular L.1) u).trans (S.other H v).symm)
      ((S.here H w).trans (S.other H v).symm)
    · change u-v=(tail F y l u-tail F y k v)*θ
      rw [S.calm L.1,S.same H v 0]
      exact (mul_div_cancel₀ _ R).symm
    change w-v=(tail F x k w-tail F y k v)*θ
    rw [G,S.same H v 0]
    exact add_sub_cancel_left _ _
  simp only [Current.hom,scale,w,θ,add_sub_cancel_left]
  field_simp
  ring

end
end Torus.Duplex.Ridge.Crest
