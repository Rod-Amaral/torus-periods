import TorusFiveArborBranchAll
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {c s l:ℕ}

namespace Branch
variable {h a₁ b₁ u₁ t₁:ℕ}

theorem Thins.direct (J:Thins p m n t d)
    (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (P:8<p) (X:2≤k) (Y:p≤k^4)
    (C:Common m U S) (B:Safe m n f g U R S T)
    (L:p≤a*S.card) (M:d+cost k (a*t)<T.card):f=g:=by
  by_contra N
  have E:S.Nonempty:=card_pos.mp (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at L
    omega)
  obtain ⟨A,Z,_,G,D,I,W₁⟩:=J U R S E C
  have L₁:p≤a*t*A.card:=by rw [mul_assoc];exact L.trans (Nat.mul_le_mul_left _ G)
  obtain ⟨W,F₁,F₂,Q⟩:=reach_cost H K N P X Y L₁
  have V:W∩T⊆D:=by
    intro v V₁
    obtain ⟨O,Y₁⟩:=mem_inter.mp V₁
    obtain ⟨x,R₁,y,R₂,X₁,E₁⟩:=Q v O
    by_contra D₁
    exact B x (Z R₁) y (Z R₂) X₁ _ Y₁ (mem_regular.mp (F₁ O)) E₁
      (W₁ x R₁ y R₂ v D₁)
  have:=card_le_card V
  have:=card_union_add_card_inter W T
  have:=upper (W∪T)
  omega

def budget (m:ℕ):ℕ:=2*m.primeFactors.card+1

theorem direct (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (M:0<m) (N:0<n) (P:8<p) (X:2≤k) (Y:p≤k^4)
    (C:Common m U univ) (B:Safe m n f g U R univ univ)
    (J:2*cost k (slots (budget m) m n)≤p):f=g:=by
  let c:=budget m
  have V:0<c:=Nat.succ_pos _
  apply (rules (p:=p) V M N).direct H K P X Y C B (a:=1) (by simp [ZMod.card])
  rw [card_univ,ZMod.card,one_mul]
  have E:=Nat.mul_div_le (p-1) c
  rw [show c=2*m.primeFactors.card+1 from rfl,add_mul,mul_assoc,one_mul] at E
  change _+cost k (slots (budget m) m n)<p
  have:=Nat.zero_le ((p-1)/c)
  unfold c budget at *
  omega

#print axioms Thins.direct
#print axioms direct

end Branch

end
end Torus.Mirror.Spin.Mixing
