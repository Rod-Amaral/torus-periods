import TorusFiveArborWCount
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g:Fin r→Polynomial (ZMod p)} {q h:Polynomial (ZMod p)} {u v:Fin r}


def slice (q:Poly) (d i:ℕ) : Poly :=
  ∑j∈range (d+1),C (q.coeff (p*i+j))*X^j

theorem slice_deg (q:Poly) (d i:ℕ) : (slice q d i).natDegree≤d :=by
  apply natDegree_sum_le_of_forall_le
  intro j J
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow,zero_add]
  exact Nat.lt_succ_iff.mp (mem_range.mp J)

theorem slice_top (q:Poly) (d i j:ℕ) :
    (slice q d i).coeff j=if j≤d then q.coeff (p*i+j) else 0:=by
  simp only [slice,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  simp

theorem recombine (D:d<p) (T:q.natDegree=p*l+d) (Z:∀n,d<n%p → q.coeff n=0):
    q=bands (fun i:Fin (l+1)=>slice q d i.val) p:=by
  ext n
  by_cases K:n≤p*l+d
  · have H:n/p<l+1:=(Nat.div_lt_iff_lt_mul (by omega:0<p)).mpr (by
      rw [add_mul,one_mul,mul_comm l];omega)
    let i:Fin (l+1):=⟨n/p,H⟩
    rw [bands,finsetSum_coeff,sum_eq_single i]
    · have Y:n=n%p+p*i.val :=(Nat.mod_add_div n p).symm
      conv_rhs=>rhs;rw [Y]
      rw [coeff_X_pow_mul,slice_top,add_comm (p*i.val),←Y]
      split
      · rfl
      rename_i W
      exact Z n (by omega)
    · intro j _ N
      by_cases W:j.val<n/p
      · apply coeff_eq_zero_of_natDegree_lt
        apply natDegree_mul_le.trans_lt
        rw [natDegree_X_pow]
        have I:=Nat.mul_le_mul_left p W
        rw [Nat.mul_succ] at I
        have :=Nat.mul_div_le n p
        have :=slice_deg q d j.val
        omega
      have U:n/p<j.val:=by
        have R:j.val≠n/p:=fun M=>N (Fin.ext M)
        omega
      have L:n<p*j.val:=by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul (by omega:0<p)).mp U
      rw [mul_comm,coeff_mul_X_pow',ite_eq_right L.not_ge]
    simp
  rw [coeff_eq_zero_of_natDegree_lt (by omega:q.natDegree<n),
    coeff_eq_zero_of_natDegree_lt ((band_degree (fun i:Fin (l+1)=>slice_deg q d i.val) p).trans_lt
      (by omega))]

theorem lacunary (Z:∀i,d< i%p → q.coeff i=0)
    (N:q≠0) (T:q.natDegree=p*l+d) (e:F→ℕ)
    (B:∀z:F,e z≤d) (M:(∑z:F,e z)=p*l+d)
    (R:∀z:F,(X-C z)^(e z)∣q) (L:2*d<p) : l=0:=by
  have E:=recombine (by omega:d<p) T Z
  apply rigidity (fun i:Fin (l+1)=>slice_deg q d i.val) _ e B M _ L
  · rw [←E,add_comm,←T,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr N
  rwa [←E]

end
end Torus.Projection.Energy.Wronski
