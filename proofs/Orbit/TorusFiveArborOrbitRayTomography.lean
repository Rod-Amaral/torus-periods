import TorusFiveArborOrbitRayParity

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

variable {m:ℤ} {V:Finset I}

variable (H:Panel q p d V f m)
include H

omit [Fact p.Prime] in
theorem Panel.two_cost (x y r c:Q) (ne:x≠y):
    (p+1-(lane V f m x r c).card)+(p+1-(lane V f m y r c).card)≤d:=by
  let G (z:Q):=p+1-(slab V f m c z).card
  have E:(∑z,G z)+V.card=q*(p+1):=by
    have B (z:Q):G z+(slab V f m c z).card=p+1:=Nat.sub_add_cancel (H.lines c z).1
    have J:=sum_congr (s₁:=univ) rfl (fun z _=>B z)
    simp only [sum_add_distrib,slab,total,sum_const,card_univ,ZMod.card,smul_eq_mul] at J
    rwa [mul_add]
  have B:∑z∈{x-c*r,y-c*r},G z≤∑z,G z:=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair (by simp [ne])] at B
  change G (x-c*r)+G (y-c*r)≤d
  have :=H.size
  omega

theorem Panel.two_tangents (x y r c:Q) (ne:x≠y):
    (singles (track p V f m x r c) ∪ singles (track p V f m y r c)).card≤(p+1)*(d+2):=by
  apply le_trans (card_union_le _ _)
  obtain ⟨lx,ax,ex,_⟩:=H.close x r c
  obtain ⟨ly,ay,ey,_⟩:=H.close y r c
  rw [singles_arc ax,singles_arc ay,ex,ey]
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ lx) (Nat.mul_le_mul_right _ ly))
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  have :=H.two_cost x y r c ne
  omega

theorem Panel.tomography (ho:2<q) (x y r:Q) (ne:x≠y):
    let n:=(apartSet (tile p V f m x r) (tile p V f m y r)).card
    n*(p+2-n)≤q*((p+1)*(d+2)):=by
  apply (singles_lower _).trans
  apply (card_le_card (H.trace ho x y r)).trans
  apply card_biUnion_le.trans
  have u:=sum_le_sum (s:=univ) (fun c _=>H.two_tangents x y r c ne)
  rwa [sum_const,card_univ,ZMod.card,smul_eq_mul] at u

theorem Panel.dichotomy (ho:2<q) (x y r:Q) (ne:x≠y):
    let n:=(apartSet (tile p V f m x r) (tile p V f m y r)).card
    n≤2*q*(d+2) ∨ p+2≤n+2*q*(d+2):=by
  let n:=(apartSet (tile p V f m x r) (tile p V f m y r)).card
  have B:=H.tomography ho x y r ne
  change n*(p+2-n)≤q*((p+1)*(d+2)) at B
  change n≤_ ∨ _≤n+_
  by_contra! e
  have G:2*q*(d+2)*(p+1)<2*(n*(p+2-n)):=by
    rcases le_total n (p+2-n) with h|h
    · have C:=Nat.mul_lt_mul_of_pos_right e.1 (show 0<p+1 by omega)
      exact C.trans_le (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ (by omega))
    · have C:=Nat.mul_lt_mul_of_pos_right (show 2*q*(d+2)<p+2-n by omega)
        (show 0<p+1 by omega)
      exact C.trans_le (by rw [mul_comm (p+2-n),←mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  rw [show 2*q*(d+2)*(p+1)=2*(q*((p+1)*(d+2))) by ring] at G
  omega

end
end Torus.OrbitRay
