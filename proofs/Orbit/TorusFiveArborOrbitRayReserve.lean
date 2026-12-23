import TorusFiveArborOrbitRayVacancy
namespace Torus.Near
open Finset Tall Trit
open scoped Classical
variable {a b d t p m n N u v r s:ℕ} {I J:Type} [Fintype I] {f:I→Point} {w:I→Fin t}

theorem Rainbow.short [NeZero m] [NeZero n] (H:Rainbow m n f w)
    (J:∀i j,w i=w j→base m f i=base m f j→i=j) (B:n<t) (Dm:2≤m):
    Fintype.card I+n<t+m*n:=by
  by_contra! R
  let D:=rich univ w 2
  have E:=H.blank J (by omega)
  have L (z:Fin t):(fibre univ w z).card≤m:=by
    have V:Set.InjOn (base m f) ↑(fibre univ w z):=fun i h j k=>J i j
      ((mem_fibre.mp h).2.trans (mem_fibre.mp k).2.symm)
    rw [←card_image_of_injOn V]
    simpa using card_le_univ ((fibre univ w z).image (base m f))
  have U₁:=sum_le_card_nsmul D (fun z=>(fibre univ w z).card) m (fun z _=>L z)
  unfold fibre at U₁
  rw [sum_card_fiberwise_eq_card_filter,smul_eq_mul] at U₁
  have U:(heavy univ w).card≤D.card*m:=U₁
  have V (z:Fin t) (_:z∈univ):(fibre univ w z).card+(if z∈D then 1 else 0)≤
      1+(if z∈D then (fibre univ w z).card else 0):=by
    unfold D
    simp only [mem_rich]
    split_ifs<;>omega
  have T:=sum_le_sum V
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,
    filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,card_univ,
    Fintype.card_fin] at T
  have S:(∑z,(fibre univ w z).card)=Fintype.card I:=by
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [S] at T
  unfold fibre at T
  rw [sum_card_fiberwise_eq_card_filter] at T
  change Fintype.card I+D.card≤t+(heavy univ w).card at T
  have X₁:D.card<n:=by omega
  have X₂:=Nat.mul_lt_mul_of_pos_right X₁ (by omega:0<m-1)
  have Bm:=NeZero.pos m
  have Y:D.card*(m-1)+D.card=D.card*m:=by
    rw [←Nat.mul_succ,show (m-1).succ=m by omega]
  have Z:n*(m-1)+n=m*n:=by
    rw [←Nat.mul_succ,show (m-1).succ=m by omega,mul_comm]
  omega

end Torus.Near
