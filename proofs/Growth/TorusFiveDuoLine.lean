import TorusFiveDuoMass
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

theorem point_eq (D:Curve p) {t x v:F} (h:hit D t x v) :
    eval x (disc D t)=(2*D.a*v-(t+x-D.b))^2:=by
  rw [disc,disc_eval]
  unfold hit height at h
  linear_combination -4*D.a*h

theorem at_most (D:Curve p) (t x:F) : (secants D univ t x).card≤2:=by
  by_cases ne:(secants D univ t x).Nonempty
  · obtain ⟨v,hv⟩:=ne
    have H:hit D t x v:=(mem_filter.mp hv).2
    have incl:secants D univ t x⊆{v,(t+x-D.b)/D.a-v}:=by
      intro w hw
      have K:hit D t x w:=(mem_filter.mp hw).2
      unfold hit height at H K
      have e:(w-v)*(D.a*(w+v)-(t+x-D.b))=0:=by linear_combination K-H
      simp only [mem_insert,mem_singleton]
      rcases mul_eq_zero.mp e with l|l
      · exact Or.inl (sub_eq_zero.mp l)
      right
      have:=D.bend
      field_simp
      linear_combination l
    exact (card_le_card incl).trans card_le_two
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem single (D:Curve p) (hp:2<p) {t x:F} (c:(secants D univ t x).card=1) :
    eval x (disc D t)=0:=by
  obtain ⟨v,hv⟩:=card_pos.mp (by omega:0<(secants D univ t x).card)
  have e:=point_eq D (mem_filter.mp hv).2
  have h:=solve hp (D:=D) (t:=t) (w:=-(2*D.a*v-(t+x-D.b))) (x:=x) (by rwa [neg_sq])
  have g:=card_le_one.mp c.le v hv _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [eq_div_iff (mul_ne_zero (two_ne hp) D.bend)] at g
  have j:2*D.a*v-(t+x-D.b)=0:=by
    apply mul_left_cancel₀ (two_ne hp)
    linear_combination g
  rw [e,j];ring

theorem double (D:Curve p) (hp:2<p) (odd:2*m+1=p) {t x:F}
    (c:1<(secants D univ t x).card) : eval x (disc D t)^m=1:=by
  obtain ⟨v,hv,w,hw,n⟩:=one_lt_card.mp c
  have e:=point_eq D (mem_filter.mp hv).2
  have r:=point_eq D (mem_filter.mp hw).2
  have ne:2*D.a*v-(t+x-D.b)≠0:=by
    intro z
    rw [z,zero_pow (by decide:2≠0)] at e
    rw [e,eq_comm,sq_eq_zero_iff] at r
    apply n
    apply mul_left_cancel₀ (mul_ne_zero (two_ne hp) D.bend)
    linear_combination z-r
  rw [e,←pow_mul,show 2*m=p-1 by omega,ZMod.pow_card_sub_one_eq_one ne]

#print axioms double

end
end Torus.Mirror.Spin.Duo
