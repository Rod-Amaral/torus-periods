import Mathlib.Algebra.MvPolynomial.CommRing
import TorusFiveArborOrbitRayJetBezout

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

theorem partial_degree (i:Bool) (F:Plane K):
    (pderiv i F).totalDegree≤F.totalDegree-1:=by
  conv_lhs=>rw [F.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro u hu
  rw [pderiv_monomial]
  by_cases e:u i=0
  · simp [e]
  apply (totalDegree_monomial_le _ _).trans
  change wt _ ≤_
  have X:wt u≤F.totalDegree:=le_totalDegree hu
  rw [wt_def] at X ⊢
  cases i <;>simp <;>omega

theorem along_degree (F G:Plane K):
    (along F G).totalDegree≤G.totalDegree+F.totalDegree:=by
  rw [along_calc]
  apply (totalDegree_sub ..).trans
  have E:=partial_degree false F
  have E':=partial_degree true F
  have D:=partial_degree false G
  have D':=partial_degree true G
  exact max_le ((totalDegree_mul ..).trans (by omega)) ((totalDegree_mul ..).trans (by omega))

theorem jet_degree (F G:Plane K) (n:ℕ):
    (jet (along F) n G).totalDegree≤G.totalDegree+n*F.totalDegree:=by
  induction n with
  | zero=>simp [jet_zero]
  | succ n ih=>
    rw [jet_succ,add_mul,one_mul]
    exact (along_degree ..).trans (by omega)

theorem lead_regular (F:Plane K) (i:Bool) (B:eval x (pderiv i F)≠0):Regular (along F) x:=by
  refine ⟨X (!i)-C (x (!i)),by simp,?_⟩
  cases i <;>simp [along_calc,B]

end
end Torus.OrbitRay.Jet
