import TorusFiveArborOrbitRayGaleClusters
namespace Torus.Duplex.Ridge.Apex
open Halo (price)
open Crest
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

def owned (F:Board q a (b+1) t) (y:ZMod 2) (P:ZMod (q^b)) (i j:Fin t) (h:ℤ):=
  (rest F y P i j).filter (fun l=>h ≡ F.h (l,y,0) [ZMOD (2^level F y P i j l:ℕ)])

theorem force (S:Pair F x y P i j) (I:l∈rest F y P i j) (H:k=i ∨ k=j)
    (J:m=i ∨ m=j) (N:k≠m) (W:w∈(still F x y i)ᶜ)
    (E:F.S (l,y,u)=F.S (k,y,v)):
    l∈owned F y P i j (F.h (k,x,w)):=by
  have L:=member.mp I
  have A:l≠k:=by intro z;subst k;tauto
  have D:=S.separate (S.base J) (S.base H) N.symm
  let θ:=(w-v)/(tail F y m 0-tail F y k 0)
  let z:=v+(tail F y l 0-tail F y k 0)*θ
  have B:F.h (k,y,v) ≡ F.h (l,y,u) [ZMOD (2^a:ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp E.symm
  have C:aim F y P i j l k v:=(down maxDepth B).trans (S.fixed I (le_refl _) y u)
  unfold aim at C
  have Y:=(S.fixed I (le_refl _) y z).trans C.symm
  refine mem_filter.mpr ⟨I,?_⟩
  by_contra Z
  have U:¬F.h (k,x,w) ≡ F.h (k,y,v) [ZMOD (2^level F y P i j l:ℕ)]:=
    fun e=>Z (e.trans C)
  have G:=S.moving H J N W
  have xy:=S.xy
  apply (F.ok (k,y,v) (l,y,z) (k,x,w) (by simp [A.symm]) (by simp [xy.symm])
    (by simp [A]) (chase Y U) ?_).2.1 rfl
  apply Fair.ray (c:=θ) (((S.regular L.1) z).trans (S.other H v).symm)
    ((S.here H w).trans (S.other H v).symm)
  · change z-v=(tail F y l z-tail F y k v)*θ
    rw [S.calm L.1,S.same H v 0]
    exact add_sub_cancel_left _ _
  change w-v=(tail F x k w-tail F y k v)*θ
  rw [G,S.same H v 0]
  exact (mul_div_cancel₀ _ D).symm

end
end Torus.Duplex.Ridge.Apex
