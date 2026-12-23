import TorusFiveArborOrbitRayPerfect

namespace Torus.OrbitRay.Jet
open Finset Polynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

variable {I:Type} {t z:I→K} {i j k:I} {p:ℕ}

variable {a b c l r f s u:K}

def quadraticForm {R:Type} [CommRing R] (a b c l r f x y:R):R:=
  a*x^2+b*x*y+c*y^2+l*x+r*y+f

def curve (a b c l r f:K):Plane K:=
  quadraticForm (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)
    (MvPolynomial.C l) (MvPolynomial.C r) (MvPolynomial.C f)
    (MvPolynomial.X false) (MvPolynomial.X true)

theorem quad_terms {U:Finset Power} (F:Plane K) (B:∀u∈U,wt u≤2):
    ∃a b c l r f:K,∑u∈U,MvPolynomial.monomial u (F.coeff u)=curve a b c l r f:=by
  induction U using Finset.induction_on with
  | empty=>exact ⟨0,0,0,0,0,0,by simp [curve,quadraticForm]⟩
  | @insert u U h ih=>
    obtain ⟨a,b,c,l,r,f,E⟩:=ih (fun u m=>B u (mem_insert_of_mem m))
    have L:=B u (mem_insert_self ..)
    rw [wt_def] at L
    rw [sum_insert h,E,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_bool]
    have V:u true=0 ∧ u false=0 ∨ u true=0 ∧ u false=1 ∨ u true=0 ∧ u false=2 ∨
      u true=1 ∧ u false=0 ∨ u true=1 ∧ u false=1 ∨ u true=2 ∧ u false=0:=by omega
    rcases V with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
    · refine ⟨a,b,c,l,r,f+F.coeff u,?_⟩
      simp only [x,y,curve,quadraticForm,map_add];ring
    · refine ⟨a,b,c,l+F.coeff u,r,f,?_⟩
      simp only [x,y,curve,quadraticForm,map_add];ring
    · refine ⟨a+F.coeff u,b,c,l,r,f,?_⟩
      simp only [x,y,curve,quadraticForm,map_add];ring
    · refine ⟨a,b,c,l,r+F.coeff u,f,?_⟩
      simp only [x,y,curve,quadraticForm,map_add];ring
    · refine ⟨a,b+F.coeff u,c,l,r,f,?_⟩
      simp only [x,y,curve,quadraticForm,map_add];ring
    refine ⟨a,b,c+F.coeff u,l,r,f,?_⟩
    simp only [x,y,curve,quadraticForm,map_add];ring

theorem quad_eq (B:F.totalDegree≤2):∃a b c l r f:K,F=curve a b c l r f:=by
  rw [F.as_sum]
  exact quad_terms F (fun _ m=>(MvPolynomial.le_totalDegree m).trans B)

end
end Torus.OrbitRay.Jet
