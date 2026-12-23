import TorusFiveArborOrbitRayDawn
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


theorem picked (X:Finset G) (V:X.card≤m) (M:0<m)
    (E:m^3≤K*energy X) (L:2*K≤d):
    m^2≤d*(∑g∈popular X d m,count X g):=by
  let f:=count X
  let P:=popular X d m
  have B (g:G):d*f g^2≤m*(f g+d*(if g∈P then f g else 0)):=by
    by_cases I:g∈P
    · rw [ite_eq_left I]
      have C:=(count_le X g).trans V
      unfold f
      nlinarith only [Nat.mul_le_mul_left (d*count X g) C,Nat.zero_le (m*count X g)]
    rw [ite_eq_right I]
    have C:d*f g≤m:=(lt_of_not_ge (mt pop.mpr I)).le
    nlinarith only [Nat.mul_le_mul_right (f g) C]
  have C:=sum_le_sum (s:=univ) (fun g _=>B g)
  rw [←mul_sum,←mul_sum,sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter] at C
  have A:2*m^3≤m*(m^2+d*(∑g∈P,f g)):=by
    have H:2*m^3≤d*energy X:=by
      nlinarith only [Nat.mul_le_mul_right (energy X) L,E]
    apply (H.trans C).trans
    unfold f
    rw [mass]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left V 2) _)
  apply Nat.le_of_mul_le_mul_left _ M
  change m*m^2≤m*(d*∑g∈P,f g)
  nlinarith only [A]

theorem picked_size (X:Finset G) (V:X.card≤m) (M:0<m)
    (E:m^3≤K*energy X) (L:2*K≤d):
    m≤d*(popular X d m).card:=by
  have A:=picked X V M E L
  have B:=sum_le_card_nsmul (popular X d m) (count X) m (fun g _=>(count_le X g).trans V)
  rw [smul_eq_mul] at B
  apply Nat.le_of_mul_le_mul_right _ M
  rw [mul_assoc,←sq]
  exact A.trans (Nat.mul_le_mul_left d B)

theorem pop_bound (T:Finset G) (M:0<T.card) (K:ℕ):
    (popular T K T.card).card≤K*T.card:=by
  have H:=lower (popular T K T.card) (count T) (fun _ I=>pop.mp I)
  have B:∑g∈popular T K T.card,count T g≤T.card^2:=by
    rw [←mass]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ M
  rw [mul_assoc,←sq]
  exact H.trans (Nat.mul_le_mul_left _ B)

end
end Torus.Duplex.Ridge.Dawn
