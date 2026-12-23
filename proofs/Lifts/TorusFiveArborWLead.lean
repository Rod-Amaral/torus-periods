import TorusFiveArborWScale
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


open Matrix

theorem top_det (M:Matrix (Fin r) (Fin r) Poly) (n:Fin r→ℕ)
    (H:∀i j,(M i j).natDegree≤n i) :
    M.det.coeff (∑i,n i) = (Matrix.of fun i j=>(M i j).coeff (n i)).det:=by
  rw [det_apply',finsetSum_coeff,det_apply']
  apply sum_congr rfl
  intro σ _
  have K:=top_prod univ (fun j=>M (σ j) j) (fun j=>n (σ j)) (fun j _=>H _ _)
  rw [Equiv.sum_comp σ n] at K
  rw [←map_intCast (C:F→+*Poly),coeff_C_mul,K]
  rfl

theorem deg_det (M:Matrix (Fin r) (Fin r) Poly) (n:Fin r→ℕ)
    (H:∀i j,(M i j).natDegree≤n i) :
    M.det.natDegree ≤ ∑i,n i :=by
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [←map_intCast (C:F→+*Poly)]
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,←Equiv.sum_comp σ n]
  exact (natDegree_prod_le _ _).trans (sum_le_sum fun _ _=>H _ _)

def frame (f:Fin r→Poly) : Matrix (Fin r) (Fin r) Poly :=
  Matrix.of fun i j=>scaled (f i) j.val

theorem frame_top (f:Fin r→Poly) :
    (frame f).det.coeff (∑i,(f i).natDegree)=
      (∏i,(f i).leadingCoeff) * (vandermonde fun i=>((f i).natDegree:F)).det :=by
  rw [top_det (frame f) (fun i=>(f i).natDegree) (fun i j=>scaled_le (f i) j.val)]
  simp only [frame,of_apply,scaled_top]
  have A:=det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i=>((f i).natDegree:F)) (fun i=>descPochhammer F i.val)
    (fun i=>descPochhammer_natDegree F i.val) (fun i=>monic_descPochhammer F i.val)
  rw [A,←det_mul_column]
  simp only [of_apply,descPochhammer_eval_eq_descFactorial]

end
end Torus.Projection.Energy.Wronski
