import TorusFiveSpinMoment
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Polynomial
variable {D:Curve p}

theorem signed_sum (hp:2<p) (h:∀x∈S,delta D x≠0) (odd:2*m+1=p) (hu:1≤u) (size:41*u^2≤p)
    (wide:5*p^2+2*u*p≤u*e^2) (pe:0<e) :
    -((S.card:ℤ)*e) ≤ ∑x∈S,balance S (disc D) m x := by
  let L:=balance S (disc D) m
  have bound:(∑x∈S,L x^2)≤(S.card:ℤ)*e^2:=by
    have le:=card_le_univ S
    rw [ZMod.card] at le
    have total:=second_count hp h odd hu size
    have g:S.card*(5*p)+2*(u*p)≤u*e^2:=by nlinarith
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>sq_nonneg _)).trans
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hu: (0:ℤ)<u)
    apply total.trans
    rw [mul_left_comm (↑u:ℤ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast g) (by positivity)
  have f:=sum_le_sum (s:=S) (fun x _=>(show -2*(e:ℤ)*L x≤L x^2+e^2 by
    nlinarith only [sq_nonneg (L x+(e:ℤ))]))
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at f
  change -((S.card:ℤ)*e) ≤ ∑x∈S,L x
  apply le_of_mul_le_mul_left _ (by positivity:(0:ℤ)<2*e)
  nlinarith only [f,bound]

#print axioms signed_sum
end
end Torus.Mirror.Spin
