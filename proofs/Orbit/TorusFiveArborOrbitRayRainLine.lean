import TorusFiveArborOrbitRayRain
namespace Torus.Duplex.Ridge.Rain
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {X Y:Finset (ZMod q)} {x y z g:ZMod q} {T:Finset (ZMod q×ZMod q)}


def lin (x:F) (p:F×F):F:=p.1+x*p.2

theorem single (p r:F×F) (N:p≠r):
    (univ.filter (fun x=>lin x p=lin x r)).card≤1:=by
  apply card_le_one.mpr
  intro u U v V
  have B:= (mem_filter.mp U).2
  have C:= (mem_filter.mp V).2
  unfold lin at B C
  have E:(u-v)*(p.2-r.2)=0:=by linear_combination B-C
  rcases mul_eq_zero.mp E with E|E
  · exact sub_eq_zero.mp E
  have W:=sub_eq_zero.mp E
  rw [W] at B
  exact False.elim (N (Prod.ext (add_right_cancel B) W))

theorem total_collisions (T:Finset (F×F)):
    ∑x:F,(collisions T (lin x)).card≤q*T.card+T.card^2:=by
  let f:=fun p r:F×F=>(univ.filter (fun x=>lin x p=lin x r)).card
  have E:∑x:F,(collisions T (lin x)).card=∑p∈T,∑r∈T,f p r:=by
    simp only [f,collisions,card_filter,sum_product]
    rw [sum_comm]
    exact sum_congr rfl (fun p _=>sum_comm)
  have L (p r:F×F):f p r≤(if r=p then q else 0)+1:=by
    by_cases D:r=p
    · subst r
      simp [f,ZMod.card]
    rw [ite_eq_right D,zero_add]
    exact single p r (Ne.symm D)
  rw [E]
  apply le_trans (sum_le_sum (s:=T) (fun p _=>sum_le_sum (s:=T) (fun r _=>L p r)))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq']
  rw [sum_congr rfl (g:=fun _=>q) (fun p P=>ite_eq_left P),sum_const,smul_eq_mul]
  exact le_of_eq (by ring)

theorem one_direction (T:Finset (F×F)) (H:0<T.card):
    ∃x:F,min q T.card≤2*(T.image (lin x)).card:=by
  obtain ⟨x,_,L⟩:=exists_min_image univ (fun x:F=>(collisions T (lin x)).card) univ_nonempty
  have C:=card_nsmul_le_sum univ (fun x:F=>(collisions T (lin x)).card) _ L
  rw [card_univ,ZMod.card,smul_eq_mul] at C
  have D:=C.trans (total_collisions T)
  refine ⟨x,?_⟩
  let a:=(T.image (lin x)).card
  have W:q*T.card≤a*(q+T.card):=by
    apply Nat.le_of_mul_le_mul_right _ H
    have B:T.card^2≤a*(collisions T (lin x)).card:=coll T (lin x)
    nlinarith only [Nat.mul_le_mul_left q B,Nat.mul_le_mul_left a D]
  have Q:0<q:=(Fact.out:q.Prime).pos
  rcases le_total q T.card with J|J
  · rw [min_eq_left J]
    apply Nat.le_of_mul_le_mul_right _ H
    nlinarith only [W,Nat.mul_le_mul_left a J]
  rw [min_eq_right J]
  apply Nat.le_of_mul_le_mul_right _ Q
  nlinarith only [W,Nat.mul_le_mul_left a J]

end
end Torus.Duplex.Ridge.Rain
