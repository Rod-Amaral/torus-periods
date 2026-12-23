import TorusFiveArborWPad
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g:Fin r→Polynomial (ZMod p)} {q h:Polynomial (ZMod p)} {u v:Fin r}


def bands (f:Fin r→Poly) (m:ℕ) := ∑i:Fin r,X^(m*i.val)*f i

theorem band_degree {f:Fin (l+1)→Poly} (D:∀i,(f i).natDegree≤d) (m:ℕ) :
    (bands f m).natDegree≤d+m*l := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow,add_comm]
  exact Nat.add_le_add (D i) (Nat.mul_le_mul_left m (Nat.lt_succ_iff.mp i.isLt))

theorem band_top {f:Fin (l+1)→Poly} (D:∀i,(f i).natDegree≤d) (M:0<m) :
    (bands f m).coeff (d+m*l)=(f (Fin.last l)).coeff d := by
  rw [bands,finsetSum_coeff,sum_eq_single (Fin.last l)]
  · exact coeff_X_pow_mul _ _ _
  · intro j _ N
    have B:j.val<l:=by
      have K:j.val≠l:=fun U=>N (Fin.ext U)
      have :=j.isLt
      omega
    apply coeff_eq_zero_of_natDegree_lt
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow,add_comm]
    exact Nat.add_lt_add_of_le_of_lt (D j) (Nat.mul_lt_mul_of_pos_left B M)
  simp

def value (f:Fin r→Poly) (z:F) := ∑i:Fin r,C (z^i.val)*f i

theorem repeated (f:Fin r→Poly) (z:F) :
    (X-C z)^p ∣ bands f p-value f z := by
  rw [sub_pow_char,←map_pow,ZMod.pow_card,bands,value,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [pow_mul,map_pow,←sub_mul]
  exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow _ _ _) _

theorem same (f:Fin r→Poly) (z:F): (bands f p).eval z=(bands f 1).eval z := by
  simp only [bands,eval_finsetSum,eval_mul,eval_pow,eval_X,pow_mul,ZMod.pow_card,pow_one]

theorem span (H:q=bands f p) (L:(X-C z)^a ∣ q) (N:¬(X-C z)^p ∣ q) (U:a≤p) :
    ∃g:Poly,Uses f g ∧ g≠0 ∧ (X-C z)^a ∣ g:=by
  subst q
  have B:=repeated f z
  refine ⟨value f z,⟨fun i=>z^i.val,rfl⟩,fun K=>N (by rwa [K,sub_zero] at B),?_⟩
  have T:=dvd_sub L ((pow_dvd_pow _ U).trans B)
  rwa [sub_sub_cancel] at T

end
end Torus.Projection.Energy.Wronski
