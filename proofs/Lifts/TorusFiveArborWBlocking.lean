import TorusFiveArborWScan
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g h:Polynomial (ZMod p)} {x y:ι→ZMod p} {s:Finset ι} {t c:ZMod p}


theorem power (s:Finset ι) (y:ι→F) (z:F) :
    (X-C z)^(s.filter fun u=>y u=z).card∣product s y :=by
  let S:=s.filter fun u=>y u=z
  have K:(X-C z)^S.card=∏u∈S,(X-C (y u)):=by
    rw [←prod_const]
    apply prod_congr rfl
    intro u U
    rw [(mem_filter.mp U).2]
  rw [K]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

theorem product_size (s:Finset ι) (y:ι→F) :
    product s y≠0 ∧ (product s y).natDegree=s.card:=by
  induction s using Finset.induction_on with
  | empty=>simp [product]
  | @insert u s N ih=>
    rw [show product (insert u s) y=(X-C (y u))*product s y from prod_insert N]
    exact ⟨mul_ne_zero (X_sub_C_ne_zero _) ih.1,by
      rw [natDegree_mul (X_sub_C_ne_zero _) ih.1,natDegree_X_sub_C,ih.2,
        card_insert_of_notMem N,add_comm]⟩

theorem gaps (N:s.card=p*l+d) (B:∀t c:F,l≤(s.filter fun u=>x u=t*y u+c).card)
    (n:ℕ) (D:d<n%p) : (product s y).coeff n=0:=by
  have hp:0<p:=(Fact.out (p:=p.Prime)).pos
  by_cases H:s.card<n
  · exact coeff_eq_zero_of_natDegree_lt ((product_size s y).2.trans_lt H)
  let i:=n/p
  have X₀:n%p+p*i=n:=Nat.mod_add_div n p
  have I:n<p*(i+1):=by rw [Nat.mul_succ];have:=Nat.mod_lt n hp;omega
  have J:i≤l:=le_of_not_gt fun L=>by
    have :=Nat.mul_le_mul_left p L.le
    omega
  have L (t:F):(X-C t)^(l-i) ∣ scanPoly i n s x y 1:=by
    apply grid _ n
    intro c
    rw [one_mul,Nat.add_sub_of_le J]
    have K:=B t (-c)
    have E:(s.filter fun u=>x u=t*y u+ -c)=s.filter fun u=>t*y u-x u=c:=by
      apply filter_congr
      intro u _
      rw [←sub_eq_add_neg,eq_sub_iff_add_eq,sub_eq_iff_eq_add',eq_comm]
    rw [E] at K
    exact (pow_dvd_pow _ K).trans (power s (fun u=>t*y u-x u) c)
  have E:s.card-n<p*(l-i):=by rw [Nat.mul_sub];omega
  have G:=grid_bound L ((scan_degree I s x y).trans_lt E)
  rw [←main_coeff I s x y,G,coeff_zero]

theorem blocking (N:s.card=p*l+d) (B:∀t c:F,l≤(s.filter fun u=>x u=t*y u+c).card)
    (M:∀c:F,(s.filter fun u=>y u=c).card≤d) (D:2*d<p) : l=0:=by
  have K:=product_size s y
  apply lacunary (gaps N B) K.1 (K.2.trans N) (fun z=>(s.filter fun u=>y u=z).card) M
    _ (power s y) D
  rw [sum_card_fiberwise_eq_card_filter]
  simpa using N

end
end Torus.Projection.Energy.Wronski
