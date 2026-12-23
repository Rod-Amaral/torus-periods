import TorusFiveChordCorrelation
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {S:Finset (ZMod p)} {Q:ZMod p→Polynomial (ZMod p)} {u d:ℕ}

structure Family (S:Finset F) (Q:F→P) : Prop where
  degree : ∀ t∈S,(Q t).natDegree=2
  monic : ∀ t∈S,(Q t).Monic
  reduced : ∀ t∈S,Squarefree (Q t)
  copies : ∀ t∈S,(S.filter (fun v=>Q v=Q t)).card≤2
  avoid : ∀ t∈S,∀ x∈S,t≠x→ ¬IsSquare (eval x (Q t))

def balance (S:Finset F) (Q:F→P) (m:ℕ) (x:F) : ℤ := ∑ t∈S,sign m (eval x (Q t))

theorem Family.row_sum (h:Family S Q) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p)
    (t:F) (ht:t∈S) :
    (u:ℤ)*(∑v∈S,corr m (Q t) (Q v))≤(S.card:ℤ)*(5*p)+2*(u*p) := by
  have b (v:F) (hv:v∈S) : (u:ℤ)*corr m (Q t) (Q v)≤5*p+
      (if Q v=Q t then (u:ℤ)*p else 0) := by
    split
    · have c:=corr_trivial m (Q t) (Q v)
      nlinarith
    next ne=>
      rw [add_zero]
      have z:(Q t*Q v).natDegree≤4:=natDegree_mul_le.trans (by
        rw [h.degree t ht,h.degree v hv])
      exact corr_sharp z (obstruction (h.monic t ht) (h.monic v hv) (h.reduced t ht)
        (by rw [h.degree t ht,h.degree v hv]) ne) odd hu size
  rw [mul_sum]
  apply (sum_le_sum b).trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h.copies t ht)
    (by positivity))

theorem Family.upper (h:Family S Q) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p) :
    (u:ℤ)*(∑ x:F,(balance S Q m x)^2)≤(S.card:ℤ)*(S.card*(5*p)+2*(u*p)) := by
  have w : (∑t∈S,∑v∈S,corr m (Q t) (Q v))=∑x:F,(balance S Q m x)^2 := by
    simp only [corr]
    simp_rw [sum_comm (s:=S) (t:=univ)]
    simp only [balance,pow_two,sum_mul_sum]
  rw [←w,mul_sum]
  apply (sum_le_sum (h.row_sum odd hu size)).trans
  rw [sum_const,nsmul_eq_mul]

#print axioms Family.upper
end
end Torus.Chord
