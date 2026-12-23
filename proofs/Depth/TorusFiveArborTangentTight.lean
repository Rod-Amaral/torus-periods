import TorusFiveArborTangentAverage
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

theorem covered (D:∀j:F,2≤(S j).card) (R:p≤(rays S i A).card+2)
    (N:h≠i) (X:B∉S h) :
    ∃r∈rays S i A,A+r*(h-i)=B:=by
  let T:=univ \ S h
  let g:=fun r:F=>A+r*(h-i)
  have L:(rays S i A).image g⊆T:=by
    intro b Y
    obtain ⟨r,H,rfl⟩:=mem_image.mp Y
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_rays.mp H).2.2 h N⟩
  have E:(rays S i A).image g=T:=by
    apply eq_of_subset_of_card_le L
    rw [card_image_of_injOn (by
      exact fun _ _ _ _ Y=>mul_right_cancel₀ (sub_ne_zero.mpr N) (add_left_cancel Y))]
    have U:T.card+(S h).card=p:=by
      simpa [T,ZMod.card] using card_sdiff_add_card_eq_card (subset_univ (S h))
    have:=D h
    omega
  apply mem_image.mp (show B∈(rays S i A).image g by
    rw [E];exact mem_sdiff.mpr ⟨mem_univ _,X⟩)

theorem disjoint (D:∀j:F,2≤(S j).card) (R:p≤(rays S i A).card+2)
    (N:l≠i) (Y:Private S l B σ) : σ∉rays S i A:=by
  intro Q
  let T:=(univ.erase i).erase l
  have W:∀h∈T,∃r∈rays S i A,A+r*(h-i)=B+σ*(h-l):=by
    intro h H
    obtain ⟨J,U⟩:=mem_erase.mp H
    exact covered D R (mem_erase.mp U).1 (Y.2.2 h J)
  choose! g U V using W
  have J:T.card≤((rays S i A).erase σ).card:=by
    apply card_le_card_of_injOn g
    · intro h H
      exact mem_erase.mpr ⟨(mem_rays.mp (U h H)).apart Y N.symm (V h H),U h H⟩
    intro h H j J E
    apply (mem_rays.mp (U h H)).unique Y N.symm (V h H)
    rw [E]
    exact V j J
  unfold T at J
  rw [card_erase_of_mem (mem_erase.mpr ⟨N,mem_univ _⟩),card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card,card_erase_of_mem Q] at J
  have L:=Private.limit N S A
  have P:=card_pos.mpr (show (rays S i A).Nonempty from ⟨_,Q⟩)
  have W' := D l
  omega

theorem spare (D:∀j:F,2≤(S j).card) (R:p≤(rays S i A).card+2)
    (N:l≠i) (B:F) : (rays S l B).card≤1:=by
  have L:rays S l B⊆(univ.erase 0) \ rays S i A:=by
    intro σ Q
    have H:=mem_rays.mp Q
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨H.1,mem_univ _⟩,disjoint D R N H⟩
  have W:rays S i A ⊆ univ.erase 0:=
    fun _ Q=>mem_erase.mpr ⟨(mem_rays.mp Q).1,mem_univ _⟩
  have U:=card_sdiff_add_card_eq_card W
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at U
  have:=card_le_card L
  omega

end Torus.Pencil.Arbor.Depth.Tangent
