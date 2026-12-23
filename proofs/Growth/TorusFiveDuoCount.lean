import TorusFiveDuoCharge
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}
local notation "P" => Polynomial (ZMod p)

theorem inside (g:Closed D S T) {t:F} (ht:t∈S) :
    (∑x∈S,(secants D univ t x).card)≤(∑x∈S,(secants D T t x).card)+2:=by
  have b (x:F) (hx:x∈S) :
      (secants D univ t x).card≤(secants D T t x).card+(if t=x then 2 else 0):=by
    split
    · exact (at_most D t x).trans (by omega)
    next n=>
      rw [add_zero]
      apply card_le_card
      intro v hv
      have j:=(mem_filter.mp hv).2
      exact mem_filter.mpr ⟨g.paired t ht x hx n v j,j⟩
  have w:=sum_le_sum b
  rwa [sum_add_distrib,sum_ite_eq,ite_eq_left ht] at w

theorem error_count (D:Curve p) (hp:2<p) (odd:2*m+1=p) (S:Finset F) (t:F) :
    2*(wrong S m (disc D t)).card+2*S.card≤2*(∑x∈S,(secants D univ t x).card)+p+3:=by
  have z:(univ.filter (fun x:F=>eval x (disc D t)=0)).card≤2:=by
    have d:(disc D t).natDegree=2:=quad_degree _ _
    apply le_trans _ d.le
    apply card_le_degree_of_subset_roots
    intro x h
    exact (mem_roots (show disc D t≠0 from (quad_monic _ _).ne_zero)).mpr (mem_filter.mp h).2
  have out:(∑x:F,if x∈S then 0 else (2:ℕ))+2*S.card=2*p:=by
    have w (x:F) : (if x∈S then 0 else (2:ℕ))+(if x∈S then 2 else 0)=2:=by split <;> decide
    have r:=sum_congr (s₁:=univ) rfl (fun x _=>w x)
    rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at r
    conv_lhs at r => rhs;rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
    omega
  have f:=sum_le_sum (s:=univ) (fun x _=>charge D hp odd S t x)
  simp only [sum_add_distrib,←mul_sum] at f
  conv_rhs at f => lhs;lhs;rw [←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum]
  have u:=all_lines D t
  unfold wrong
  rw [card_filter] at z ⊢
  omega

theorem nine (g:Closed D S T) (hp:2<p) (odd:2*m+1=p)
    (lim:2*V.card≤p+3) (q:p≤2*V.card+1) (many:p≤S.card+V.card+2) {t:F} (ht:t∈S)
    (val:(∑x∈S,(secants D T t x).card)≤p+3-2*V.card) :
    (wrong S m (disc D t)).card≤9:=by
  have u:=inside g ht
  have w:=error_count D hp odd S t
  omega

#print axioms nine

end
end Torus.Mirror.Spin.Duo
