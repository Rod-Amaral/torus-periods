import TorusFiveArborOrbitRayNonzeroDisc

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} [Fintype I] {t z:I→K} {i j k:I} {p:ℕ}

variable [Fintype K]

theorem Cloud.most [CharP K p] (A:Cloud t z)
    (fixed:∀x:K,x^p=x) (N:Fintype.card K=p) (R:129*d+128≤p)
    (L:Fintype.card I+d=p+1) (B:(2:K)≠0) (T:(3:K)≠0):
    ∃a b c l r f:K,(∃x y:K,y≠0 ∧ quadraticForm a b c l r f x y≠0) ∧
      ∃J:Finset I,Fintype.card I≤J.card+4*d ∧
      ∀i∈J,quadraticForm a b c l r f (t i) (z i)=0:=by
  obtain ⟨G,P,U,J,M,X₀⟩:=A.quad_cover fixed N R L B
  obtain ⟨a,b,c,l,r,f,rfl⟩:=quad_eq U
  refine ⟨r^2-4*c*f,2*b*r-4*c*l,b^2-4*a*c,4*b*f-2*l*r,2*b*l-4*a*r,l^2-4*a*f,
    ?_,J,M,?_⟩
  · obtain ⟨i,H⟩:=card_pos.mp (show 0<J.card by omega)
    obtain ⟨s,u,W,E⟩:=X₀ i H
    obtain ⟨w,V,Q⟩:=disc_nonzero B T P (ne_of_eq_of_ne (split_terms E).1 W)
    exact ⟨t i,w,V,by rwa [←disc_eq]⟩
  intro i H
  obtain ⟨s,u,_,E⟩:=X₀ i H
  rw [←disc_eq]
  exact (split_terms E).2

end
end Torus.OrbitRay.Jet
