import TorusFiveChordDiscriminant
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {S:Finset (ZMod p)} {Q:ZMod p→Polynomial (ZMod p)} {u d:ℕ}

theorem meets {A B E t x:F} (hp:2<p) (ne:A≠0)
    (h:IsSquare ((t+x-B)^2-4*A*(t*x+E))) :
    ∃s:F,A*s^2+B*s+E=(t+x)*s-t*x := by
  obtain ⟨v,e⟩:=(isSquare_iff_exists_sq _).mp h
  let s:=(v+t+x-B)/(2*A)
  have f:2*A*s=v+t+x-B:=mul_div_cancel₀ _ (mul_ne_zero (two_ne hp) ne)
  have z:(2*A*s-(t+x-B))^2=(t+x-B)^2-4*A*(t*x+E):=by
    rw [e,f];ring
  refine ⟨s,?_⟩
  apply mul_left_cancel₀ (show 2*2*A≠0 from mul_ne_zero (mul_ne_zero (two_ne hp) (two_ne hp)) ne)
  linear_combination z

theorem many (color:F→Fin d) (hd:0<d) :
    ∃S:Finset F,p≤d*S.card ∧ ∀t∈S,∀x∈S,color t=color x := by
  by_contra no
  let _:NeZero d:=⟨hd.ne'⟩
  have sm (i:Fin d) (_:i∈(univ:Finset (Fin d))) :
      d*(univ.filter (fun x:F=>color x=i)).card<p := by
    refine lt_of_not_ge (fun e=>no ⟨_,e,?_⟩)
    intro t ht x hx
    exact (mem_filter.mp ht).2.trans (mem_filter.mp hx).2.symm
  have j:=sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin d)) sm
  rw [←mul_sum,sum_card_fiberwise_eq_card_filter] at j
  simp [ZMod.card] at j

theorem hits (hd:0<d) (size:65600*d^2≤p) (color:F→Fin d)
    (A B E:F) (ne:A≠0) :
    ∃ t x s:F, t≠x ∧ color t=color x ∧ A*s^2+B*s+E=(t+x)*s-t*x := by
  have hp:2<p:=by nlinarith
  obtain ⟨S,sz,g⟩:=many color hd
  have big:2≤S.card:=by
    by_contra! no
    nlinarith [Nat.mul_le_mul_left d no.le]
  by_contra bad
  apply sz.not_gt
  apply Family.sparse (Q:=discriminant A B E) _ hd size
  apply disc_family A B E hp big
  intro t ht x hx n h
  obtain ⟨s,e⟩:=meets hp ne h
  exact bad ⟨t,x,s,n,g t ht x hx,e⟩

#print axioms hits
end
end Torus.Chord
