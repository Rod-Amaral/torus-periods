import TorusFiveArborOrbitRayJetCombo

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {I:Type} [Fintype I]

def restrict (L:Plane K→ₗ[K] (I→K)) (n:ℕ):Filtered K n→ₗ[K] (I→K):=
  L.comp (restrictTotalDegree Bool K n).subtype

theorem hilbertBound (pF:Prime F) (dv:¬F∣G) (n:ℕ)
    (L:Plane K→ₗ[K] (I→K)) (hl:∀A B,L (F*A+G*B)=0)
    (sur:Function.Surjective (restrict L (n+F.totalDegree+G.totalDegree))):
    Fintype.card I≤F.totalDegree*G.totalDegree:=by
  let D:=n+F.totalDegree+G.totalDegree
  have K₁:=Submodule.finrank_mono (member_relations pF dv n)
  have K₂:=LinearMap.finrank_range_add_finrank_ker (relations F G n)
  have K₃:LinearMap.range (combo F G n)≤LinearMap.ker (restrict L D):=by
    rintro y ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (hl x.1.val x.2.val)
  have K₄:=Submodule.finrank_mono K₃
  have K₅:=LinearMap.finrank_range_add_finrank_ker (combo F G n)
  have T:finrank K (Combo K F.totalDegree G.totalDegree n)=
      finrank K (Filtered K (n+G.totalDegree))+finrank K (Filtered K (n+F.totalDegree)):=finrank_prod
  rw [T] at K₅
  have K₆:=LinearMap.finrank_range_add_finrank_ker (restrict L D)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi] at K₆
  have K₇:=hilbert K F.totalDegree G.totalDegree n
  unfold D at *
  omega

theorem countBound (pF:Prime F) (dv:¬F∣G) (L:Plane K→ₗ[K] (I→K))
    (hl:∀A B,L (F*A+G*B)=0)
    (separate:∀i:I,∃A:Plane K,∀j:I,L A j=if i=j then 1 else 0):
    Fintype.card I≤F.totalDegree*G.totalDegree:=by
  choose A HA using separate
  let N:=univ.sup (fun i=>(A i).totalDegree)
  apply hilbertBound pF dv N L hl
  intro u
  let M:=N+F.totalDegree+G.totalDegree
  have H (i:I):(A i).totalDegree≤M:=
    le_trans (le_sup (s:=univ) (f:=fun i=>(A i).totalDegree) (mem_univ i))
      (show N≤M by unfold M;omega)
  let V (i:I):Filtered K M:=⟨A i,(mem_restrictTotalDegree _ _ _).mpr (H i)⟩
  refine ⟨∑i,u i • V i,?_⟩
  change restrict L M _=_
  rw [map_sum]
  funext j
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change ∑i,u i*L (A i) j=u j
  simp [HA]

end
end Torus.OrbitRay.Jet
