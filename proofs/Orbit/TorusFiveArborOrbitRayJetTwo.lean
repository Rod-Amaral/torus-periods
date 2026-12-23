import TorusFiveArborOrbitRayJetFrob

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

variable {J:Type} [Fintype J] {a b v₀ g:J→Plane K}

local instance instDom2 : Fintype (Domain 2):=Fintype.ofEquiv _ (Equiv.ofBijective _ (powers_bij 2)).symm

theorem independent_two (K:Type) [Field K]:
    Independent (fun i:Domain 2=>(monomial i.val 1: Plane K)) 2:=by
  constructor
  · intro i
    exact (totalDegree_monomial_le _ _).trans i.property
  intro c E i
  have B:=congrArg (fun P:Plane K=>P.coeff i.val) E
  rw [combine,coeff_sum,show (0:Plane K).coeff i.val=0 from rfl,sum_eq_single_of_mem i (mem_univ i)] at B
  · simpa only [smul_eq_C_mul,coeff_C_mul,coeff_monomial,ite_true,mul_one] using B
  intro j _ ne
  have h:i.val≠j.val:=fun e=>ne (Subtype.ext e.symm)
  simp [smul_eq_C_mul,coeff_C_mul,coeff_monomial,h]

theorem many_bound [CharP K p] (H:ManyPoints F w₀ p) (fixed:∀z:K,z^p=z):
    Fintype.card I*5≤F.totalDegree*(62+26*F.totalDegree+p*2):=by
  let A:=Equiv.ofBijective _ (powers_bij 2)
  have C:Fintype.card (Domain 2)=6:=(Fintype.card_congr A).trans (by decide)
  exact H.bound (independent_two K) C fixed

theorem has_partial [CharP K p] (h:F≠0) (lo:0<F.totalDegree) (hi:F.totalDegree<p):
    ∃b:Bool,pderiv b F≠0:=by
  obtain ⟨a,A⟩:=take_peak h
  have L:=A.top
  rw [wt_def] at L
  obtain ⟨b,B⟩:∃b:Bool,0<a b:=by
    by_cases H:0<a true
    · exact ⟨true,H⟩
    exact ⟨false,by omega⟩
  let t:=a-Finsupp.single b 1
  have U:t+Finsupp.single b 1=a:=by
    ext x
    by_cases C:x=b
    · subst x
      simp [t]
      omega
    simp [t,C]
  have D:t b+1=a b:=by simpa using DFunLike.congr_fun U b
  have J:a b<p:=by cases b<;>omega
  refine ⟨b,?_⟩
  intro e
  have E:=coeff_pderiv (i:=b) F t
  rw [e,show (0:Plane K).coeff t=0 from rfl,U,←Nat.cast_add_one,D] at E
  have N:(a b:K)≠0:=fun v=>J.not_ge (Nat.le_of_dvd B ((CharP.cast_eq_zero_iff K p _).mp v))
  exact mul_ne_zero (mem_support_iff.mp A.mem) N E.symm

end
end Torus.OrbitRay.Jet
