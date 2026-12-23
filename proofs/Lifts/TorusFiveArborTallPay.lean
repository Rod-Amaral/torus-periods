import TorusFiveArborTrailSquare
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}


namespace Tall
open Torus.Shear
variable {f:ι→Point} {M N:ℕ} {S:Finset ι} {r:ℤ} {A B:Point}

def budget (p m h:ℕ) := p^m + h*(p^m-p^(m-1))

def Graph (p m:ℕ) (f:ι→Point) (E:Finset ι):=
  ∀u∈E,∀v∈E,u≠v → ∃j<m,Torus.Tree.Exact p j ((f v).1-(f u).1) ∧ (p:ℤ)^j∣(f v).2-(f u).2

theorem Graph.follows (Q:Graph p m f E): Follows p m (fun i=>(f i).1) (fun i=>(f i).2) E:=by
  intro u U v V k _ D
  by_cases L:u=v
  · subst u;simp
  obtain ⟨j,_,T,X⟩:=Q _ U _ V L
  have B:k≤j:=by by_contra! R;exact T.2 ((pow_dvd_pow _ R).trans D)
  exact (pow_dvd_pow _ B).trans X

theorem charge_pair (P:p.Prime)
    (Q:∃j<m,Torus.Tree.Exact p j (B.1-A.1) ∧ (p:ℤ)^j∣B.2-A.2) :
    long p m (A.2,A.1) (B.2,B.1) ≤ Torus.PrimeBudget.both p m h A B:=by
  obtain ⟨j,J,T,D⟩:=Q
  rw [lower (A:=(A.2,A.1)) (B:=(B.2,B.1)) P J D T.1 T.2,Torus.PrimeBudget.both]
  by_cases K:(p:ℤ)^(j+1)∣B.2-A.2
  · exact (Torus.PrimeBudget.charge P J (A:=A) (B:=B) (h:=h) ⟨T.1,T.2,K⟩).trans (Nat.le_add_left _ _)
  rw [lower P J T.1 D K]
  exact Nat.le_add_right _ _

theorem unit_only (Q:∃j<m,Torus.Tree.Exact p j (B.1-A.1) ∧ (p:ℤ)^j∣B.2-A.2)
    (H:B.1-A.1≡r*(B.2-A.2) [ZMOD ↑(p^m:ℕ)]):¬(p:ℤ)∣r:=by
  intro D
  obtain ⟨j,J,T,L⟩:=Q
  rw [Nat.cast_pow] at H
  apply T.2
  apply (H.of_dvd (pow_dvd_pow _ J)).dvd_iff.mpr
  rw [pow_succ']
  exact mul_dvd_mul D L

end Tall

end Torus.Compression.Pivot.Majority.Rays.Fan
