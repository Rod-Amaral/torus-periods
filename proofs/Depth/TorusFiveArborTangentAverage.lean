import TorusFiveArborTangentCross
namespace Torus.Pencil.Arbor.Depth.Tangent
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {a₁ r₁ : ZMod p → ZMod p}

theorem lineBound (E:∀i:F,Private S i (a₁ i) (r₁ i)) (N:i≠l) :
    (∑h:F, if sameAt a₁ r₁ h i l then 1 else 0 : ℕ) ≤ 1:=by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact card_le_one.mpr fun _ X _ Y=>(E i).unique (E l) N
    (mem_filter.mp X).2.2.2 (mem_filter.mp Y).2.2.2

theorem upper (E:∀i:F,Private S i (a₁ i) (r₁ i)):
    ∑h:F,∑i:F, contacts a₁ r₁ h i < p*(p-1):=by
  obtain ⟨i,_,l,_,N,Q⟩:=exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=univ) (t:=univ.erase (0:F)) (f:=r₁) (by
      rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card];have:0<p:=(prime p).pos;omega)
    (fun j _=>mem_erase.mpr ⟨(E j).1,mem_univ _⟩)
  rw [sum_comm]
  calc
    _ < ∑_i:F,(p-1):=by
      apply sum_lt_sum
      · intro j _
        unfold contacts
        rw [sum_comm, show p-1=∑_l∈univ.erase j,1 by simp [card_erase_of_mem,ZMod.card]]
        exact sum_le_sum fun _ H=>lineBound E (mem_erase.mp H).1.symm
      refine ⟨i,mem_univ _,?_⟩
      unfold contacts
      rw [sum_comm, show p-1=∑_l∈univ.erase i,1 by simp [card_erase_of_mem,ZMod.card]]
      apply sum_lt_sum (fun _ H=>lineBound E (mem_erase.mp H).1.symm)
      refine ⟨l,mem_erase.mpr ⟨N.symm,mem_univ _⟩,?_⟩
      have W (h:F) : ¬sameAt a₁ r₁ h i l:=fun Y=>(E i).apart (E l) N Y.2.2 Q
      simp [W]
    _ = _:=by simp [ZMod.card]

theorem average (E:∀i:F,∃A r:F,Private S i A r):
    2*(∑i:F,(S i).card) < p*(p+1):=by
  choose a₁ r₁ H using E
  have B:=sum_le_sum (s:=univ) (fun h _=>low H h)
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at B
  have V:=upper H
  have W:0<p:=(prime p).pos
  rw [show p*(p+1)=p*(p-1)+p*2 by rw [←mul_add];congr 1;omega]
  omega

theorem small (E:∀i:F,∃A r:F,Private S i A r):
    ∃i:F,2*(S i).card<p+1:=by
  by_contra! L
  have B:=sum_le_sum (s:=univ) (fun h _=>L h)
  rw [←mul_sum,sum_const,card_univ,ZMod.card,smul_eq_mul] at B
  exact (average E).not_ge B

end Torus.Pencil.Arbor.Depth.Tangent
