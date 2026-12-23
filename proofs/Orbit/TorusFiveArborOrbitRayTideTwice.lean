import TorusFiveArborOrbitRayTideAvg
namespace Torus.Duplex.Ridge.Tide
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}


def thin (S:Finset (G q)):Prop:=
  ∀g:G q,((off S).filter (fun x=>quot x=g)).card≤2

theorem thin.twice (H:thin S) (f:G q→ℤ) (A:∀g,0≤f g):
    (∑p∈off S,f (quot p))≤2*∑g∈derived S,f g:=by
  let V:=derived S
  have E:(∑p∈off S,f (quot p))=
      ∑g∈V,∑p∈off S,if quot p=g then f g else 0:=by
    rw [sum_comm]
    apply sum_congr rfl
    intro p I
    rw [sum_ite_eq,ite_eq_left (show quot p∈V from mem_image_of_mem _ I)]
  rw [E,mul_sum]
  apply sum_le_sum
  intro g _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast H g) (A g)

theorem thin.high (H:thin S) (u:Pt q→ℤ):
    norm (avg (off S) quot u)≤4*(∑g:G q,(count (derived S) g:ℤ)*|corr u g|):=by
  let T:=derived S
  let f:=fun x y:G q=>|corr u (x/y)|
  have E:(∑x∈T,∑y∈T,f x y)=∑g:G q,(count T g:ℤ)*|corr u g|:=by
    have B (g:G q):(count T g:ℤ)*|corr u g|=
        ∑p∈T×ˢT,if quot p=g then |corr u g| else 0:=by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      have Q:reps T g=(T×ˢT).filter (fun p=>quot p=g):=by
        ext ⟨x,y⟩
        rw [rep,mem_filter,mem_product]
        exact and_assoc.symm
      rw [count,Q]
    rw [←sum_product',sum_congr rfl (fun g _=>B g),sum_comm]
    apply sum_congr rfl
    intro p _
    change |corr u (quot p)|=_
    rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  rw [avg_norm,←E]
  have C (p:G q×G q):(∑r∈off S,corr u (quot p/quot r))≤2*∑y∈T,f (quot p) y:=by
    exact (sum_le_sum (s:=off S) (fun r _=>le_abs_self _)).trans
      (H.twice (f (quot p)) (fun y=>abs_nonneg _))
  have D:=sum_le_sum (s:=off S) (fun p _=>C p)
  rw [←mul_sum] at D
  have L:=H.twice (fun x=>∑y∈T,f x y) (fun _=>sum_nonneg (fun _ _=>abs_nonneg _))
  linarith only [D,L]

theorem thin.sq (H:thin S) (A:0≤norm (avg (off S) quot u)) (Z:∑p,u p=0):
    norm (avg (off S) quot u)^2≤128*energy (derived S)*(q:ℤ)^2*(norm u)^2:=by
  have C:=pow_le_pow_left₀ A (H.high u) 2
  have E:=sum_mul_sq_le_sq_mul_sq univ (fun g=>(count (derived S) g:ℤ)) (fun g=>|corr u g|)
  have V:∑g:G q,(count (derived S) g:ℤ)^2=(energy (derived S):ℤ):=by
    simp [energy]
  simp only [sq_abs,V] at E
  have B:=E.trans (mul_le_mul_of_nonneg_left (norm_bound Z) (by positivity))
  nlinarith only [C,B]

end
end Torus.Duplex.Ridge.Tide
