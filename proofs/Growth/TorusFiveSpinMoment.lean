import TorusFiveSpinPool
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}

def disc (D:Curve p) := discriminant D.a D.b D.c

theorem square_free (hp:2<p) (v:delta D x≠0) : Squarefree (disc D x) := by
  apply quad_free hp
  intro e
  apply mul_ne_zero (show (2:F)*2*D.a≠0 from mul_ne_zero
    (mul_ne_zero (two_ne hp) (two_ne hp)) D.bend) v
  unfold delta height
  linear_combination e

theorem row_sum (hp:2<p) (h:∀x∈S,delta D x≠0) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p)
    (t:F) (ht:t∈S) :
    (u:ℤ)*(∑v∈S,corr m ((disc D) t) ((disc D) v))≤(S.card:ℤ)*(5*p)+2*(u*p) := by
  have b (v:F) (hv:v∈S) : (u:ℤ)*corr m ((disc D) t) ((disc D) v)≤5*p+
      (if (disc D) v=(disc D) t then (u:ℤ)*p else 0) := by
    split
    · have c:=corr_trivial m ((disc D) t) ((disc D) v)
      nlinarith
    next ne=>
      rw [add_zero]
      have z:((disc D) t*(disc D) v).natDegree≤4:=natDegree_mul_le.trans (by
        unfold disc discriminant;rw [quad_degree,quad_degree])
      exact corr_sharp z (obstruction (quad_monic _ _) (quad_monic _ _) (square_free hp (h t ht))
        (by unfold disc discriminant;rw [quad_degree,quad_degree]) ne) odd hu size
  rw [mul_sum]
  apply (sum_le_sum b).trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast disc_copies D.a D.b D.c t S)
    (by positivity))

theorem second_count (hp:2<p) (h:∀x∈S,delta D x≠0) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p) :
    (u:ℤ)*(∑ x:F,(balance S (disc D) m x)^2)≤(S.card:ℤ)*(S.card*(5*p)+2*(u*p)) := by
  have w : (∑t∈S,∑v∈S,corr m ((disc D) t) ((disc D) v))=∑x:F,(balance S (disc D) m x)^2 := by
    simp only [corr]
    simp_rw [sum_comm (s:=S) (t:=univ)]
    simp only [balance,pow_two,sum_mul_sum]
  rw [←w,mul_sum]
  apply (sum_le_sum (row_sum hp h odd hu size)).trans
  rw [sum_const,nsmul_eq_mul]

#print axioms second_count

end
end Torus.Mirror.Spin
