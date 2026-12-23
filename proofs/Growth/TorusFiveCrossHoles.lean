import TorusFiveCrossBuckets
namespace Torus.Transversal
open Finset Strips Stack
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} {I:Type} [Fintype I] {f:I→Point} {i j:I}

open TwoRows Mirror.Spin
local notation "T" => ZMod 3
variable {F G H:I→Point} {l:ZMod 3} {v:ZMod (3^k)}


structure Coupled (k:ℕ) (F G H:I→Point) : Prop where
  fixed : ∀ i j,Strips.col 3 (F i)=Strips.col 3 (F j)
  third : ∀ i j,Strips.col 3 (H i)=Strips.col 3 (H j)
  side : ∀ i,Strips.col 3 (G i)≠Strips.col 3 (F i)
  avoid : ∀ i j,i≠j→¬Line 3 (3^(k+2)) (F i) (F j) (G i)
  apart : ∀ i t,¬Line 3 (3^(k+2)) (F i) (G i) (H t)

theorem Coupled.missing (m:Coupled k F G H) (a:DenseRow k l F) (e:DenseRow k l H)
    (many:1<(basket F v).card) (full:3≤(basket H v).card) : False := by
  obtain ⟨i,hi,j,hj,n⟩:=one_lt_card.mp many
  have B:=(slope_step (Tree.prime 3) (m.fixed i j) (m.avoid i j n) (a.common a hj hi)).2
  let u:=digit 3 (3^(k+1)) (F i)
  let w:=digit 3 (3^(k+1)) (G i)
  let x:=Strips.col 3 (F i)
  let y:=Strips.col 3 (G i)
  let z:=Strips.col 3 (H i)
  have ne:y-x≠0:=sub_ne_zero.mpr (m.side i)
  obtain ⟨t,ht,eq⟩:=e.covers full (u+(w-u)*(z-x)/(y-x))
  apply m.apart i t
  apply (cut_line (by omega:k+1<k+2) B (e.common a ht hi)).mpr
  rw [show k+2-(k+1)=1 by omega,pow_one,plane_line (Tree.prime 3)]
  change (y-x)*(digit 3 (3^(k+1)) (H t)-u)=(w-u)*(Strips.col 3 (H t)-x)
  rw [eq,m.third t i,add_sub_cancel_left,mul_div_cancel₀ _ ne]

theorem Coupled.bound (m:Coupled k F G H) (a:DenseRow k l F) (e:DenseRow k l H) :
    3*Fintype.card I≤7*3^k := by
  have t:∑v:ZMod (3^k), ((basket F v).card+2*(basket H v).card)≤∑_v:ZMod (3^k),7:=by
    apply sum_le_sum
    intro v _
    have:=a.le v
    have:=e.le v
    by_cases g:1<(basket F v).card
    · have h:¬3≤(basket H v).card:=m.missing a e g;omega
    omega
  unfold basket at t
  rw [sum_add_distrib,←mul_sum,sum_card_fiberwise_eq_card_filter,
    sum_card_fiberwise_eq_card_filter,sum_const,card_univ,ZMod.card,smul_eq_mul] at t
  simp at t
  rw [mul_comm (3^k)] at t
  omega

#print axioms Coupled.bound

end
end Torus.Transversal
