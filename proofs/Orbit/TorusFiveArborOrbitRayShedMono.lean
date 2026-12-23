import TorusFiveArborOrbitRayShedSlopes
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

open Mirror.Spin Strips
variable {S:Finset (ZMod q)} {A B:ZMod q→ZMod q} {s:ZMod 2}


theorem Single.monochrome (Z:Single F x y P i)
    (H:∀u∈S,F.S (i,x,u)=r):2*S.card≤q+3:=by
  by_cases L:S.Nonempty
  · obtain ⟨o,O⟩:=L
    obtain ⟨j,J,V⟩:=Z.slot (tail F x i o)
    have E (u) (U:u∈S):tail F x i u=tail F x i o:=
      Z.trit ((H u U).trans (H o O).symm)
    have C (u) (U:u∈S) (v) (V:v∈S):
        F.E (i,x,v)=F.E (i,x,u):=
      Weighted.near Z.here Z.here ((E v V).trans (E u U).symm)
    have D (u) (U:u∈S) (w):F.E (j,y,w)=F.E (i,x,u):=
      Weighted.near (Z.right J) Z.here ((Z.calm J w 0).trans (V.trans (E u U).symm))
    have R:F.Solid (j,y):=fun w=>
      Weighted.near (Z.right J) (Z.right J) (Z.calm J w 0)
    apply width (A:=F.ordinate (i,x)) _ (unbent (arc R))
    · intro u U v V N w B
      have xy:=Z.xy
      apply forbid (i:=pos (i,x) u) (j:=pos (i,x) v) (k:=pos (j,y) w)
        (by simp [pos,N]) (by simp [pos,xy]) (by simp [pos,xy]) (Or.inl rfl)
        (Fair.twin ((H u U).trans (H v V).symm)) (C u U v V) (D u U w)
      rwa [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
    intro u U v V w W a b c B
    apply forbid (i:=pos (i,x) u) (j:=pos (i,x) v) (k:=pos (i,x) w)
      (by simp [pos,a]) (by simp [pos,b]) (by simp [pos,c]) (Or.inl rfl)
      (vertical x _ _ _) (C u U v V) (C u U w W)
    rwa [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  rw [not_nonempty_iff_eq_empty.mp L,card_empty];omega

end
end Torus.Duplex.Ridge.Peel
