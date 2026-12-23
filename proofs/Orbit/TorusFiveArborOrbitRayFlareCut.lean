import TorusFiveArborOrbitRayFlarePatch
namespace Torus.Duplex.Ridge.Flare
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


variable {A:Finset (ZMod q)} {z:ℤ}

def cube (Y:ZMod q→ℤ) (V:Finset (ZMod q)) (d:ℕ):Prop:=
  ∀v∈V,∀w∈V,Y w ≡ Y v [ZMOD (2^d:ℕ)]

theorem Patch.misses (Z:Patch F x y P i j h n s U) (I:A⊆U) (M:h≤A.card)
    (L:∀t∈A,∀v∈V,∀w∈V,
      Line 2 (2^a) (loc y (F.h (j,y,v))) (loc y (F.h (j,y,w))) (loc x (F.h (i,x,t)))):
    V.card≤n:=by
  have C:F.Solid (j,y):=fun w=>Z.within w 0
  apply Z.gain.thin (F.ordinate (i,x)) (F.ordinate (j,y)) A V M _ (arc C)
  · exact fun v J=>Z.different v (I J)
  · intro t T v J w K N B
    have xy:=Z.xy
    apply forbid (i:=pos (j,y) v) (j:=pos (j,y) w) (k:=pos (i,x) t)
      (by simp [pos,N]) (by simp [pos,xy.symm]) (by simp [pos,xy.symm]) (Or.inl rfl)
      (L t T v J w K) (Z.within w v) (Z.across (I T) v).symm
    rwa [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  intro v J w K t T
  exact Z.sharp v (I J) w (I K) t (I T)

theorem Patch.cut (Z:Patch F x y P i j h n s U) (I:A⊆U) (M:h≤A.card)
    (L:cube (fun v=>F.h (j,y,v)) V d)
    (H:∀t∈A,∀v∈V,¬F.h (i,x,t) ≡ F.h (j,y,v) [ZMOD (2^d:ℕ)]):
    V.card≤n:=
  Z.misses I M (fun t T v J w K=>chase (L v J w K) (H t T v J))

theorem Patch.terminal (Z:Patch F x y P i j h n s U) (M:h≤U.card)
    (L:cube (fun v=>F.h (j,y,v)) V a):V.card≤n:=
  Z.misses Subset.rfl M (fun _ _ v J w K=>
    Fair.twin ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (L w K v J)))

def rare (F:Board q a (b+1) t) (x:ZMod 2) (i:Fin t)
    (U:Finset (ZMod q)) (d:ℕ) (z:ℤ):Finset (ZMod q):=
  U.filter (fun t=>¬F.h (i,x,t) ≡ z [ZMOD (2^d:ℕ)])

theorem Patch.few (Z:Patch F x y P i j h n s U)
    (L:cube (fun v=>F.h (j,y,v)) V d) (J:u∈V) (B:n<V.card):
    (rare F x i U d (F.h (j,y,u))).card<h:=by
  by_contra! C
  apply B.not_ge
  apply Z.cut (filter_subset _ _) C L
  intro t T v H E
  exact (mem_filter.mp T).2 (E.trans (L u J v H))

end
end Torus.Duplex.Ridge.Flare
