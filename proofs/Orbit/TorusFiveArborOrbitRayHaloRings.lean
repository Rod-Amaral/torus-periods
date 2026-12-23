import TorusFiveArborOrbitRayHaloGeo
namespace Torus.Duplex.Ridge.Halo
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


def depthAt (F:Board q a (b+1) t) (x y:ZMod 2) (i j:Fin t) (u v:ZMod q):ℕ:=
  distance a (F.h (i,x,u)) (F.h (j,y,v))

theorem Cluster.sparse (Z:Cluster F x y P i j R h n s U) (I:u∈U)
    (L:∀v∈V,depthAt F x y i j u v=d):V.card≤n:=by
  let A:=U.filter (fun v=>F.S (i,x,v)=F.S (i,x,u))
  have C:F.Solid (j,y):=fun w=>Z.within w 0
  apply Z.gain.thin (F.ordinate (i,x)) (F.ordinate (j,y)) A V (Z.many u I) _ (arc C)
  · intro v J
    exact Z.different (mem_filter.mp J).1
  · intro t T v J w K N B
    obtain ⟨M,G⟩:=mem_filter.mp T
    have H:=same_distance (a:=a) (g:=F.h (i,x,u)) (m:=F.h (j,y,v)) (z:=F.h (j,y,w))
      ((L v J).trans (L w K).symm) x y
    have D:Line 2 (2^a) (loc y (F.h (j,y,v))) (loc y (F.h (j,y,w))) (loc x (F.h (i,x,t))):=by
      obtain ⟨r,s,z,o,a₁,b₁,c₁,d₁⟩:=H
      refine ⟨r,s,z,o,a₁,b₁,c₁,?_⟩
      exact (((ZMod.intCast_eq_intCast_iff _ _ _).mp G).sub (Int.ModEq.refl _)).trans d₁
    have xy:=Z.xy
    apply forbid (i:=pos (j,y) v) (j:=pos (j,y) w) (k:=pos (i,x) t)
      (by simp [pos,N]) (by simp [pos,xy.symm]) (by simp [pos,xy.symm]) (Or.inl rfl)
      D (Z.within w v) (Z.across M v).symm
    rwa [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  intro v J w K t T
  exact Z.sharp v (mem_filter.mp J).1 w (mem_filter.mp K).1 t (mem_filter.mp T).1

theorem Cluster.diff (Z:Cluster F x y P i j R h n s U) (I:u∈U)
    (L:d<a) (H:∀v∈V,F.h (j,y,v) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)])
    (N:∀v∈V,dig 2 (2^d) (F.h (j,y,v))≠dig 2 (2^d) (F.h (i,x,u))):
    V.card≤n:=Z.sparse (d:=d) I (fun v E=>distance_eq L (H v E) (N v E))

theorem Cluster.thick (Z:Cluster F x y P i j R h n s U):2*n<U.card:=by
  have B:=Z.cover
  have G:=Z.gain.rare
  have E:=Nat.mul_le_mul_right n Z.gain.bits
  nlinarith

end
end Torus.Duplex.Ridge.Halo
