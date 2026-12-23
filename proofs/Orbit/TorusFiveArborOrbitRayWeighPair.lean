import TorusFiveArborOrbitRayWeighLift
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

variable {g h:Pick t q}


theorem Track.split (A:Track F P i j g c) (B:Track F P i j h f)
    (ne:c≠f) (xy:x≠y):Disjoint (range F g x) (range F h x):=by
  apply disjoint_left.mpr
  intro r R S
  obtain ⟨u,_,U⟩:=mem_image.mp R
  obtain ⟨v,_,V⟩:=mem_image.mp S
  have E:F.h (g y u,y,u) ≡ F.h (g x u,x,u) [ZMOD (q^(b+1):ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (A.copy y x u u)
  have N:¬F.h (h x v,x,v) ≡ F.h (g x u,x,u) [ZMOD (q^(b+1):ℕ)]:=fun e=>
    ne ((A.matchAt x u).symm.trans (((digitEq (Fact.out:q.Prime).pos
      (Nat.lt_succ_self b) e).symm).trans (B.matchAt x v)))
  have D:(g x u,x,u)≠(h x v,x,v):=by
    intro W
    rw [W] at N
    exact N (Int.ModEq.refl _)
  have J:=F.ok (g x u,x,u) (g y u,y,u) (h x v,x,v) (by simp [xy]) D (by simp [xy.symm])
    (Fair.turned (U.trans V.symm)) (chase E N)
  exact covered (A.row x u) (A.row y u) (B.row x v) J

end
end Torus.Duplex.Ridge.Weighted
