import TorusFiveArborWGridOrder
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g h:Polynomial (ZMod p)} {x y:ι→ZMod p} {s:Finset ι} {t c:ZMod p}


theorem factor_small (x y:ι→F) (u:ι) : (factor x y u).natDegree≤1:=by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_C];omega
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X,zero_add]

theorem factors_size (s:Finset ι) (x y:ι→F) :
    (∏j∈s,factor x y j).natDegree≤s.card:=by
  apply (natDegree_prod_le _ _).trans
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum (s:=s)
    (fun j _=>factor_small x y j)

theorem low_read (N:n<p*(i+1)) (D:k<n) :read i n (X^k:Poly)=0:=by
  rw [read_monomial N D.le,ite_eq_right D.ne']

theorem scan_degree (N:n<p*(i+1)) (s:Finset ι) (x y:ι→F) :
    (scanPoly i n s x y 1).natDegree≤s.card-n:=by
  apply natDegree_sum_le_of_forall_le
  intro B M
  rw [one_mul]
  by_cases K:B.card<n
  · rw [low_read N K,map_zero,zero_mul,natDegree_zero]
    omega
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (factors_size _ _ _).trans
  rw [card_sdiff_of_subset (mem_powerset.mp M)]
  omega

def product (s:Finset ι) (y:ι→F):Poly:=∏u∈s,(X-C (y u))

theorem main_coeff (N:n<p*(i+1)) (s:Finset ι) (x y:ι→F):
    (scanPoly i n s x y 1).coeff (s.card-n)=(product s y).coeff n :=by
  have K:product s y=∑B∈s.powerset,X^B.card * (∏j∈s \ B,C (-y j)):=by
    simpa only [product,sub_eq_add_neg,map_neg,prod_const] using
      Finset.prod_add (fun _=> (X:Poly)) (fun j=>C (-y j)) s
  rw [K,scanPoly,finsetSum_coeff,finsetSum_coeff]
  apply sum_congr rfl
  intro B M
  rw [one_mul,coeff_C_mul,←map_prod,mul_comm (X^B.card),coeff_C_mul,coeff_X_pow]
  rcases lt_trichotomy B.card n with H|H|H
  · simp [low_read N H,H.ne']
  · have T:s.card-n=(s \ B).card*1:=by rw [mul_one,card_sdiff_of_subset (mem_powerset.mp M),H]
    rw [T,coeff_prod_of_natDegree_le _ _ 1 (fun j _=>factor_small x y j),H,
      read_monomial N le_rfl]
    simp [factor]
  have B₁:=card_le_card (mem_powerset.mp M)
  have L: (∏j∈s \ B,factor x y j).natDegree<s.card-n:=by
    apply (factors_size _ _ _).trans_lt
    rw [card_sdiff_of_subset (mem_powerset.mp M)]
    omega
  rw [coeff_eq_zero_of_natDegree_lt L]
  simp [H.ne]

end
end Torus.Projection.Energy.Wronski
