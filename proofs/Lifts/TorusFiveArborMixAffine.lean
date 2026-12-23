import TorusFiveArborMixRows
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

omit [Fact p.Prime] in
theorem factor (X:2≤k) (Y:p≤k^4):
    ∃u:ℕ,12*p≤u^2 ∧ u+2=4*k^2:=by
  obtain ⟨u,E⟩:=Nat.exists_eq_add_of_le (show 2≤4*k^2 by nlinarith)
  refine ⟨u,?_,by omega⟩
  have B:12*k^4≤u^2:=by
    have V:4≤k^2:=by nlinarith
    have L:16*k^2≤4*k^4:=by nlinarith [Nat.mul_le_mul_right (4*k^2) V]
    nlinarith [congrArg (fun x:ℕ=>x^2) E]
  exact (Nat.mul_le_mul_left 12 Y).trans B

theorem affine (H:∑x,f x=0) (P:2<p) (N:delta D y≠0)
    (U:∀x∈V,x≠y) (L:∀x∈V,slope D y x≠0) (X:2≤k) (Y:p≤k^4):
    ∑x,(∑v∈V,f (maps D y v x))^2≤(4*(k:ℤ)^2)*V.card*norm f:=by
  obtain ⟨u,A,B⟩:=factor X Y
  let G:=fun i:F×F=>slope D y i.2=slope D y i.1
  rw [rows f L,←sum_filter_add_sum_filter_not _ G]
  apply le_trans (add_le_add (parallel f L (filter_subset _ _)
    (fun _ I=>(mem_filter.mp I).2)) (limit H P N U L (filter_subset _ _)
    (fun _ I=>(mem_filter.mp I).2) A))
  have E:(u:ℤ)+2=4*(k:ℤ)^2:=by exact_mod_cast B
  rw [←E]
  exact le_of_eq (by ring)

theorem nonzero (U:∀z∈T,delta D z≠0) (I:v∈pool D T y):slope D y v≠0:=by
  obtain ⟨_,_,G,K⟩:=mem_filter.mp I
  have Z:=delta_flip D G
  intro E
  rw [slope,neg_eq_zero] at E
  rw [E,mul_zero] at Z
  exact mul_ne_zero (U _ K) (pow_ne_zero _ (sub_ne_zero.mpr G)) Z

#print axioms affine

end
end Torus.Mirror.Spin.Mixing
